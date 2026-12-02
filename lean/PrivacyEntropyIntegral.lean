import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The entropy integral identity for two balanced finite spectra.
Zero eigenvalues are permitted. All entropies in this module use nats. -/

open Filter MeasureTheory Set
open scoped Topology

namespace PrivacyEntropyIntegral

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Entropy of a finite nonnegative spectrum, using the value zero for a zero entry. -/
def spectrumEntropy (xs : ι → ℝ) : ℝ := -∑ i, xs i * Real.log (xs i)

private def kernel (xs ys : ι → ℝ) (u : ℝ) : ℝ :=
  (∑ i, Real.log (u + xs i)) - ∑ i, Real.log (u + ys i)

private def primitive (xs ys : ι → ℝ) (u : ℝ) : ℝ :=
  (∑ i, (u + xs i) * Real.log (u + xs i)) -
    ∑ i, (u + ys i) * Real.log (u + ys i)

private theorem log_bounds {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  have hp : 0 < 1 + t := by positivity
  have hlo := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlo
  have hEq : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
    field_simp
    ring
  rw [hEq] at hlo
  exact ⟨neg_le_neg_iff.mp hlo, by simpa using Real.log_le_sub_one_of_pos hp⟩

private def logResidual (u z : ℝ) : ℝ := Real.log (u + z) - Real.log u - z / u

private theorem abs_logResidual_le {u z : ℝ} (hu : 0 < u) (hz : 0 ≤ z) :
    |logResidual u z| ≤ (z / u) ^ 2 := by
  have hup : 0 < u + z := by positivity
  have ht : 0 ≤ z / u := div_nonneg hz hu.le
  have hrewrite : Real.log (u + z) - Real.log u = Real.log (1 + z / u) := by
    rw [← Real.log_div hup.ne' hu.ne']
    congr 1
    field_simp
  have ⟨hlo, hhi⟩ := log_bounds ht
  have hDiff : z / u - z / u / (1 + z / u) = (z / u) ^ 2 / (1 + z / u) := by
    have hp : 0 < 1 + z / u := by positivity
    field_simp
    ring
  have hTerm : (z / u) ^ 2 / (1 + z / u) ≤ (z / u) ^ 2 := by
    simpa using div_le_div_of_nonneg_left (sq_nonneg (z / u)) zero_lt_one
      (show 1 ≤ 1 + z / u by linarith)
  unfold logResidual
  rw [hrewrite, abs_of_nonpos (sub_nonpos.mpr hhi)]
  linarith

private theorem kernel_eq_residuals (xs ys : ι → ℝ)
    (htrace : (∑ i, xs i) = ∑ i, ys i) (u : ℝ) :
    kernel xs ys u = (∑ i, logResidual u (xs i)) - ∑ i, logResidual u (ys i) := by
  simp only [kernel, logResidual, Finset.sum_sub_distrib, ← Finset.sum_div, htrace]
  ring

private theorem abs_kernel_le (xs ys : ι → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hys : ∀ i, 0 ≤ ys i)
    (htrace : (∑ i, xs i) = ∑ i, ys i) {u : ℝ} (hu : 0 < u) :
    |kernel xs ys u| ≤ ((∑ i, (xs i) ^ 2) + ∑ i, (ys i) ^ 2) * (u ^ 2)⁻¹ := by
  rw [kernel_eq_residuals xs ys htrace]
  have hTriangle : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa using abs_sub_le x 0 y
  calc
    _ ≤ |∑ i, logResidual u (xs i)| + |∑ i, logResidual u (ys i)| := hTriangle _ _
    _ ≤ (∑ i, |logResidual u (xs i)|) + ∑ i, |logResidual u (ys i)| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ i, (xs i / u) ^ 2) + ∑ i, (ys i / u) ^ 2 :=
      add_le_add (Finset.sum_le_sum (fun i _ => abs_logResidual_le hu (hxs i)))
        (Finset.sum_le_sum (fun i _ => abs_logResidual_le hu (hys i)))
    _ = _ := by
      simp_rw [div_eq_mul_inv, mul_pow, ← Finset.sum_mul, inv_pow, add_mul]

private theorem shifted_log_intervalIntegrable (z b : ℝ) :
    IntervalIntegrable (fun u => Real.log (u + z)) volume 0 b := by
  simpa only [add_sub_cancel_right] using
    (intervalIntegral.intervalIntegrable_log' (a := 0 + z) (b := b + z)).comp_add_right z

private theorem shifted_log_sum_intervalIntegrable (zs : ι → ℝ) (b : ℝ) :
    IntervalIntegrable (fun u => ∑ i, Real.log (u + zs i)) volume 0 b := by
  have h : (∑ i, fun u => Real.log (u + zs i)) = (fun u => ∑ i, Real.log (u + zs i)) := by
    funext u
    exact Finset.sum_apply u Finset.univ (fun i u => Real.log (u + zs i))
  rw [← h]
  exact IntervalIntegrable.sum Finset.univ (fun i _ => shifted_log_intervalIntegrable (zs i) b)

private theorem kernel_intervalIntegrable (xs ys : ι → ℝ) (b : ℝ) :
    IntervalIntegrable (kernel xs ys) volume 0 b :=
  (shifted_log_sum_intervalIntegrable xs b).sub (shifted_log_sum_intervalIntegrable ys b)

private theorem kernel_integrable (xs ys : ι → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hys : ∀ i, 0 ≤ ys i) (htrace : (∑ i, xs i) = ∑ i, ys i) :
    IntegrableOn (kernel xs ys) (Ioi 0) := by
  have hLocal : IntegrableOn (kernel xs ys) (Ioc 0 1) := (kernel_intervalIntegrable xs ys 1).1
  have hPow : IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi 1) := by
    have h : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h
    intro u hu
    change u ^ (-(2 : ℝ)) = (u ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg (zero_le_one.trans hu.le), Real.rpow_ofNat]
  have hDominant := hPow.const_mul ((∑ i, (xs i) ^ 2) + ∑ i, (ys i) ^ 2)
  have hMeasurable : Measurable (kernel xs ys) := by unfold kernel; fun_prop
  have hTail : IntegrableOn (kernel xs ys) (Ioi 1) := by
    refine hDominant.mono' hMeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact abs_kernel_le xs ys hxs hys htrace (zero_lt_one.trans hu)
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left zero_le_one]
  rw [← hUnion, integrableOn_union]
  exact ⟨hLocal, hTail⟩

private def primitiveResidual (u z : ℝ) : ℝ :=
  (u + z) * Real.log (u + z) - (u * Real.log u + z * Real.log u + z)

private theorem primitiveResidual_bounds {u z : ℝ} (hu : 0 < u) (hz : 0 ≤ z) :
    0 ≤ primitiveResidual u z ∧ primitiveResidual u z ≤ z ^ 2 / u := by
  let t := z / u
  have ht : 0 ≤ t := div_nonneg hz hu.le
  have hp : 0 < 1 + t := by positivity
  have hzEq : u * t = z := by dsimp [t]; field_simp
  have hProduct : u * (1 + t) = u + z := by linarith
  have ⟨hlo, hhi⟩ := log_bounds ht
  have hLower : t ≤ (1 + t) * Real.log (1 + t) := by
    have h := mul_le_mul_of_nonneg_left hlo hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at h
    exact h
  have hUpper : (1 + t) * Real.log (1 + t) - t ≤ t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hhi hp.le
    nlinarith only [h]
  have hEq : primitiveResidual u z =
      u * ((1 + t) * Real.log (1 + t) - t) := by
    unfold primitiveResidual
    rw [← hProduct, Real.log_mul hu.ne' hp.ne']
    calc
      _ = u * ((1 + t) * Real.log (1 + t) - t) + (u * t - z) * (Real.log u + 1) := by ring
      _ = _ := by rw [hzEq]; ring
  rw [hEq]
  constructor
  · exact mul_nonneg hu.le (sub_nonneg.mpr hLower)
  · calc
      _ ≤ u * t ^ 2 := mul_le_mul_of_nonneg_left hUpper hu.le
      _ = _ := by dsimp [t]; field_simp

private theorem primitiveResidual_tendsto_zero (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun u => primitiveResidual u z) atTop (𝓝 0) := by
  have hMajor : Tendsto (fun u : ℝ => z ^ 2 / u) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply squeeze_zero' _ _ hMajor
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (primitiveResidual_bounds hu hz).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (primitiveResidual_bounds hu hz).2

private theorem primitive_eq_residuals (xs ys : ι → ℝ)
    (htrace : (∑ i, xs i) = ∑ i, ys i) (u : ℝ) :
    primitive xs ys u =
      (∑ i, primitiveResidual u (xs i)) - ∑ i, primitiveResidual u (ys i) := by
  simp only [primitive, primitiveResidual, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, htrace]
  ring

private theorem primitive_tendsto_zero (xs ys : ι → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hys : ∀ i, 0 ≤ ys i)
    (htrace : (∑ i, xs i) = ∑ i, ys i) :
    Tendsto (primitive xs ys) atTop (𝓝 0) := by
  have hlim (γ : ι → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
      Tendsto (fun u => ∑ i, primitiveResidual u (γ i)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun i _ => primitiveResidual_tendsto_zero _ (hγ i))
  have hs := (hlim xs hxs).sub (hlim ys hys)
  simpa only [sub_zero, ← primitive_eq_residuals xs ys htrace] using hs

private theorem integral_kernel_cutoff (xs ys : ι → ℝ) (b : ℝ) :
    (∫ u in 0..b, kernel xs ys u) = primitive xs ys b - primitive xs ys 0 := by
  have hSum (γ : ι → ℝ) :
      (∫ u in 0..b, ∑ i, Real.log (u + γ i)) =
        ∑ i, ((b + γ i) * Real.log (b + γ i) - γ i * Real.log (γ i) - b) := by
    rw [intervalIntegral.integral_finset_sum
      (fun i _ => shifted_log_intervalIntegrable (γ i) b)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_comp_add_right, integral_log]
    simp
    ring
  rw [show (fun u => kernel xs ys u) =
      fun u => (∑ i, Real.log (u + xs i)) - ∑ i, Real.log (u + ys i) from rfl,
    intervalIntegral.integral_sub
      (shifted_log_sum_intervalIntegrable xs b) (shifted_log_sum_intervalIntegrable ys b),
    hSum, hSum]
  simp only [primitive, Finset.sum_sub_distrib, zero_add]
  ring

private theorem integral_kernel_eq_entropy_sub (xs ys : ι → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hys : ∀ i, 0 ≤ ys i) (htrace : (∑ i, xs i) = ∑ i, ys i) :
    (∫ u in Ioi 0, kernel xs ys u) = spectrumEntropy xs - spectrumEntropy ys := by
  have hTop : Tendsto (fun b : ℝ => b) atTop atTop := tendsto_id
  have hIntegral := intervalIntegral_tendsto_integral_Ioi 0
    (kernel_integrable xs ys hxs hys htrace) hTop
  have hPrimitive := (primitive_tendsto_zero xs ys hxs hys htrace).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => primitive xs ys 0) atTop (𝓝 (primitive xs ys 0)))
  have hSame : Tendsto (fun b => ∫ u in 0..b, kernel xs ys u) atTop
      (𝓝 (0 - primitive xs ys 0)) := by
    simpa only [← integral_kernel_cutoff xs ys] using hPrimitive
  have hEq := tendsto_nhds_unique hIntegral hSame
  rw [hEq]
  unfold primitive spectrumEntropy
  simp only [zero_add]
  ring

/-- Finite spectra with a common index type and equal trace satisfy the
entropy identity for the logarithm of their pencil-product ratio. -/
theorem entropy_sub_eq_integral (xs ys : ι → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hys : ∀ i, 0 ≤ ys i) (htrace : (∑ i, xs i) = ∑ i, ys i) :
    spectrumEntropy xs - spectrumEntropy ys =
      ∫ u in Ioi 0, Real.log ((∏ i, (u + xs i)) / (∏ i, (u + ys i))) := by
  rw [← integral_kernel_eq_entropy_sub xs ys hxs hys htrace]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  have hxs' (i : ι) : 0 < u + xs i := add_pos_of_pos_of_nonneg hu' (hxs i)
  have hys' (i : ι) : 0 < u + ys i := add_pos_of_pos_of_nonneg hu' (hys i)
  change kernel xs ys u = Real.log ((∏ i, (u + xs i)) / (∏ i, (u + ys i)))
  rw [Real.log_div
      (Finset.prod_pos (fun i _ => hxs' i)).ne'
      (Finset.prod_pos (fun i _ => hys' i)).ne',
    Real.log_prod _ _ (fun i _ => (hxs' i).ne'),
    Real.log_prod _ _ (fun i _ => (hys' i).ne')]
  rfl

/-- Polynomial interface. Only the two positive-domain factorization
identities are required to apply the finite-spectrum theorem to a pencil. -/
theorem entropy_sub_eq_integral_of_factorizations (xs ys : ι → ℝ) (num den : ℝ → ℝ)
    (hxs : ∀ i, 0 ≤ xs i) (hys : ∀ i, 0 ≤ ys i) (htrace : (∑ i, xs i) = ∑ i, ys i)
    (hnum : ∀ u > 0, num u = ∏ i, (u + xs i))
    (hden : ∀ u > 0, den u = ∏ i, (u + ys i)) :
    spectrumEntropy xs - spectrumEntropy ys = ∫ u in Ioi 0, Real.log (num u / den u) := by
  rw [entropy_sub_eq_integral xs ys hxs hys htrace]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change Real.log ((∏ i, (u + xs i)) / (∏ i, (u + ys i))) = Real.log (num u / den u)
  rw [hnum u hu, hden u hu]

end
end PrivacyEntropyIntegral

#print axioms PrivacyEntropyIntegral.entropy_sub_eq_integral
#print axioms PrivacyEntropyIntegral.entropy_sub_eq_integral_of_factorizations
