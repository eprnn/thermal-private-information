import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
Scalar and integral reduction for the registered thermal channel. The entropy
representation and the four strict scalar floors are explicit inputs.
The channel-to-polynomial identification belongs to the physical interface.
-/

open MeasureTheory Set

namespace PrivacyReduction

noncomputable section

def a : ℝ := 2475398 / 100000000
def k : ℝ := 237699 / 100000000
def cap : ℝ := 1 / 4
def split : ℝ := k / a
def floorNats : ℝ := 1 / 4000

def cut0 : ℝ := 4851 / 1000000
def cut1 : ℝ := 254851 / 2000000
def cut2 : ℝ := 754851 / 4000000
def cut3 : ℝ := 1754851 / 8000000
def cut4 : ℝ := 1 / 4

def lowerRegion : Set ℝ := Ioc 0 split
def upperRegion : Set ℝ := Ioi split

def q (d u : ℝ) : ℝ := u ^ 2 + u + d

def tilt (u : ℝ) : ℝ := k / u - a

def droppedArgument (δ d u : ℝ) : ℝ := 1 + δ * tilt u / q d u

/-- Natural logarithm of the determinant ratio. The environment
constant coefficient e4 is supplied separately. -/
def ratioLog (δ d e4 u : ℝ) : ℝ :=
  Real.log ((u ^ 4 + u ^ 3 + (d - a * δ) * u ^ 2 + k * δ * u + e4) / (u ^ 2 * q d u))

def endpointLog (d u : ℝ) : ℝ := Real.log (droppedArgument cap d u)

def intervalFloor (lo hi : ℝ) : ℝ :=
  (∫ u in lowerRegion, endpointLog hi u) + (∫ u in upperRegion, endpointLog lo u)

private theorem a_pos : 0 < a := by norm_num [a]
private theorem cap_pos : 0 < cap := by norm_num [cap]
private theorem split_pos : 0 < split := by norm_num [split, a, k]
private theorem sep : cap * a < split := by norm_num [cap, split, a, k]

private theorem q_pos {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) : 0 < q d u := by
  unfold q
  positivity

theorem tilt_nonneg {u : ℝ} (hu : 0 < u) (hs : u ≤ split) : 0 ≤ tilt u := by
  apply sub_nonneg.mpr
  have hh : u * a ≤ k := (le_div_iff₀ a_pos).mp hs
  exact (le_div_iff₀ hu).mpr (by simpa [mul_comm] using hh)

theorem tilt_nonpos {u : ℝ} (hu : 0 < u) (hs : split ≤ u) : tilt u ≤ 0 := by
  apply sub_nonpos.mpr
  have hh : k ≤ u * a := (div_le_iff₀ a_pos).mp hs
  exact (div_le_iff₀ hu).mpr (by simpa [mul_comm] using hh)

theorem droppedArgument_pos {δ d u : ℝ} (hδ : 0 ≤ δ) (hcap : δ ≤ cap)
    (hd : 0 ≤ d) (hu : 0 < u) : 0 < droppedArgument δ d u := by
  have hq := q_pos hd hu
  by_cases hs : u ≤ split
  · have hh := tilt_nonneg hu hs
    unfold droppedArgument
    positivity
  · have hu' := lt_of_not_ge hs
    have hTilt : -a ≤ tilt u := by
      unfold tilt
      have hk : 0 ≤ k := by norm_num [k]
      linarith [div_nonneg hk hu.le]
    have hProd := mul_le_mul_of_nonneg_left hTilt hδ
    have hCapProd := mul_le_mul_of_nonneg_right hcap a_pos.le
    have hSum : 0 < q d u + δ * tilt u := by
      unfold q
      linarith [sq_nonneg u, sep]
    have hEq : droppedArgument δ d u = (q d u + δ * tilt u) / q d u := by
      unfold droppedArgument
      field_simp
    rw [hEq]
    exact div_pos hSum hq

/-- A chord between 1 and a positive argument of the natural logarithm. -/
theorem log_chord_from_one {y t : ℝ} (hy : 0 < y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * Real.log y ≤ Real.log ((1 - t) * 1 + t * y) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show y ∈ Ioi 0 from hy)
    (sub_nonneg.mpr ht1) ht0 (by ring : 1 - t + t = 1)
  simpa only [smul_eq_mul, Real.log_one, mul_zero, zero_add] using h

/-- The nonnegative environment constant term can be dropped, and the
remaining log has a uniform lower chord in the mixedness variable. -/
theorem log_ratio_lower {δ d e4 u : ℝ} (hδ : 0 ≤ δ) (hcap : δ ≤ cap)
    (hd : 0 ≤ d) (he4 : 0 ≤ e4) (hu : 0 < u) :
    δ / cap * endpointLog d u ≤ ratioLog δ d e4 u := by
  have ht0 : 0 ≤ δ / cap := div_nonneg hδ cap_pos.le
  have ht1 : δ / cap ≤ 1 := (div_le_iff₀ cap_pos).mpr (by simpa using hcap)
  have hc := droppedArgument_pos cap_pos.le le_rfl hd hu
  have hChord := log_chord_from_one hc ht0 ht1
  have hChordEq :
      (1 - δ / cap) * 1 + δ / cap * droppedArgument cap d u =
        droppedArgument δ d u := by
    unfold droppedArgument
    field_simp [cap_pos.ne']
    ring
  rw [hChordEq] at hChord
  refine hChord.trans ?_
  unfold ratioLog
  have hq := q_pos hd hu
  have hdropped := droppedArgument_pos hδ hcap hd hu
  have hDen : 0 < u ^ 2 * q d u := by positivity
  have hEq :
      (u ^ 4 + u ^ 3 + (d - a * δ) * u ^ 2 + k * δ * u + e4) / (u ^ 2 * q d u) =
        droppedArgument δ d u + e4 / (u ^ 2 * q d u) := by
    unfold droppedArgument tilt
    field_simp
    unfold q
    ring
  rw [hEq]
  have hExtra := div_nonneg he4 hDen.le
  exact (Real.log_le_log_iff hdropped (by linarith)).mpr (by linarith)

/-- On the lower integration region the endpoint log decreases with d. -/
theorem endpointLog_lower_mono {lo hi u : ℝ} (hlo : 0 ≤ lo) (hd : lo ≤ hi)
    (hu : 0 < u) (hs : u ≤ split) :
    endpointLog hi u ≤ endpointLog lo u := by
  unfold endpointLog
  rw [Real.log_le_log_iff
    (droppedArgument_pos cap_pos.le le_rfl (hlo.trans hd) hu)
    (droppedArgument_pos cap_pos.le le_rfl hlo hu)]
  unfold droppedArgument
  apply add_le_add_left
  apply div_le_div_of_nonneg_left (mul_nonneg cap_pos.le (tilt_nonneg hu hs)) (q_pos hlo hu)
  unfold q
  linarith

/-- On the upper integration region the endpoint log increases with d. -/
theorem endpointLog_upper_mono {lo hi u : ℝ} (hlo : 0 ≤ lo) (hd : lo ≤ hi)
    (hu : split ≤ u) :
    endpointLog lo u ≤ endpointLog hi u := by
  have hu' := split_pos.trans_le hu
  unfold endpointLog
  rw [Real.log_le_log_iff
    (droppedArgument_pos cap_pos.le le_rfl hlo hu')
    (droppedArgument_pos cap_pos.le le_rfl (hlo.trans hd) hu')]
  unfold droppedArgument
  apply add_le_add_left
  rw [div_le_div_iff₀ (q_pos hlo hu') (q_pos (hlo.trans hd) hu')]
  apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonneg_of_nonpos cap_pos.le (tilt_nonpos hu' hu))
  unfold q
  linarith

private theorem ratioLog_eq_normalized {δ d e4 u : ℝ}
    (hd : 0 ≤ d) (hu : 0 < u) :
    ratioLog δ d e4 u =
      Real.log (1 + (-a * δ + k * δ / u + e4 / u ^ 2) / q d u) := by
  have hq := q_pos hd hu
  unfold ratioLog
  congr 1
  field_simp
  unfold q
  ring

private theorem abs_log_one_add_bound {w : ℝ} (hw : -(1 / 2 : ℝ) ≤ w) :
    |Real.log (1 + w)| ≤ 2 * |w| := by
  have hp : 0 < 1 + w := by linarith
  rw [abs_le]
  constructor
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hinv
    have hEq : (1 + w)⁻¹ - 1 = -w / (1 + w) := by
      field_simp
      ring
    have hlower : -w / (1 + w) ≤ 2 * |w| := by
      rw [div_le_iff₀ hp]
      have h := mul_nonneg (abs_nonneg w) (show 0 ≤ 1 + 2 * w by linarith)
      nlinarith only [h, neg_abs_le w]
    rw [hEq] at hinv
    linarith
  · linarith [Real.log_le_sub_one_of_pos hp, le_abs_self w, abs_nonneg w]

private theorem ratioLog_tail_bound {δ d e4 u : ℝ} (hδ : 0 ≤ δ) (hcap : δ ≤ cap)
    (hd : 0 ≤ d) (he4 : 0 ≤ e4) (hu : 1 < u) :
    |ratioLog δ d e4 u| ≤ 2 * (a * δ + k * δ + e4) * (u ^ 2)⁻¹ := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hq := q_pos hd hu0
  have hq2 : u ^ 2 ≤ q d u := by unfold q; linarith
  have hu2 : 1 ≤ u ^ 2 := by nlinarith only [hu, sq_nonneg (u - 1)]
  have hq1 : 1 ≤ q d u := hu2.trans hq2
  have hku : 0 ≤ k * δ := mul_nonneg (by norm_num [k]) hδ
  have hu2pos : 0 < u ^ 2 := by positivity
  have hTerm1 : 0 ≤ k * δ / u := div_nonneg hku hu0.le
  have hTerm2 : 0 ≤ e4 / u ^ 2 := div_nonneg he4 hu2pos.le
  have hTerm1le : k * δ / u ≤ k * δ := by
    simpa using div_le_div_of_nonneg_left hku zero_lt_one hu.le
  have hTerm2le : e4 / u ^ 2 ≤ e4 := by
    simpa using div_le_div_of_nonneg_left he4 zero_lt_one hu2
  have hAδ := mul_nonneg a_pos.le hδ
  have hAcap : a * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hcap a_pos.le).trans (by norm_num [a, cap])
  let w := (-a * δ + k * δ / u + e4 / u ^ 2) / q d u
  have hw : -(1 / 2 : ℝ) ≤ w := by
    dsimp [w]
    rw [le_div_iff₀ hq]
    linarith only [hAcap, hq1, hTerm1, hTerm2]
  have hwAbs : |w| ≤ (a * δ + k * δ + e4) / q d u := by
    dsimp [w]
    rw [abs_div, abs_of_pos hq]
    apply (div_le_div_iff_of_pos_right hq).mpr
    rw [abs_le]
    constructor <;> linarith only [hTerm1, hTerm2, hTerm1le, hTerm2le, hAδ, hku, he4]
  have hDiv : (a * δ + k * δ + e4) / q d u ≤ (a * δ + k * δ + e4) / u ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) hu2pos hq2
  rw [ratioLog_eq_normalized hd hu0]
  calc
    |Real.log (1 + w)| ≤ 2 * |w| := abs_log_one_add_bound hw
    _ ≤ 2 * ((a * δ + k * δ + e4) / u ^ 2) := by
      exact mul_le_mul_of_nonneg_left (hwAbs.trans hDiv) (by norm_num)
    _ = _ := by ring

/-- Local logarithmic singularities of a rational function are integrable.
On the tail the normalized determinant difference decays at least as u⁻². -/
theorem ratioLog_integrable {δ d e4 : ℝ} (hδ : 0 ≤ δ) (hcap : δ ≤ cap)
    (hd : 0 ≤ d) (he4 : 0 ≤ e4) :
    IntegrableOn (ratioLog δ d e4) (Ioi 0) := by
  have hid : AnalyticOnNhd ℝ (fun u : ℝ => u) (uIcc 0 1) := analyticOnNhd_id
  have hn : AnalyticOnNhd ℝ
      (fun u : ℝ => u ^ 4 + u ^ 3 + (d - a * δ) * u ^ 2 + k * δ * u + e4)
      (uIcc 0 1) :=
    ((((hid.pow 4).add (hid.pow 3)).add
      (analyticOnNhd_const.mul (hid.pow 2))).add (analyticOnNhd_const.mul hid)).add
        analyticOnNhd_const
  have hqAnalytic : AnalyticOnNhd ℝ (fun u : ℝ => q d u) (uIcc 0 1) :=
    ((hid.pow 2).add hid).add analyticOnNhd_const
  have hden : AnalyticOnNhd ℝ (fun u : ℝ => u ^ 2 * q d u) (uIcc 0 1) :=
    (hid.pow 2).mul hqAnalytic
  have hLocal : IntegrableOn (ratioLog δ d e4) (Ioc 0 1) :=
    (hn.meromorphicOn.div hden.meromorphicOn).intervalIntegrable_log.1
  have hpow : IntegrableOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi 1) := by
    have h : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h
    intro u hu
    change u ^ (-(2 : ℝ)) = (u ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg (zero_le_one.trans hu.le), Real.rpow_ofNat]
  have hDominant := hpow.const_mul (2 * (a * δ + k * δ + e4))
  have hMeasurable : Measurable (ratioLog δ d e4) := by
    unfold ratioLog q
    fun_prop
  have hTail : IntegrableOn (ratioLog δ d e4) (Ioi 1) := by
    refine hDominant.mono' hMeasurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact ratioLog_tail_bound hδ hcap hd he4 hu
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left zero_le_one]
  rw [← hUnion, integrableOn_union]
  exact ⟨hLocal, hTail⟩

/-- Every fixed endpoint integrand is integrable on the full half-line. -/
theorem endpointLog_integrable {d : ℝ} (hd : 0 ≤ d) :
    IntegrableOn (endpointLog d) (Ioi 0) := by
  have h := ratioLog_integrable cap_pos.le (le_refl cap) hd (le_refl (0 : ℝ))
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h
  intro u hu
  rw [ratioLog_eq_normalized hd hu]
  unfold endpointLog droppedArgument tilt
  congr 1
  ring

/-- Monotonicity of the two restricted Bochner integrals on one determinant
interval. The needed integrability premises are exposed. -/
theorem integral_lower_on_interval {δ d e4 lo hi : ℝ}
    (hδ : 0 ≤ δ) (hcap : δ ≤ cap) (he4 : 0 ≤ e4)
    (hlo : 0 ≤ lo) (hdl : lo ≤ d) (hdh : d ≤ hi)
    (hRatio : IntegrableOn (ratioLog δ d e4) (Ioi 0))
    (hLeft : IntegrableOn (endpointLog hi) lowerRegion)
    (hRight : IntegrableOn (endpointLog lo) upperRegion) :
    δ / cap * intervalFloor lo hi ≤ ∫ u in Ioi 0, ratioLog δ d e4 u := by
  have hs : lowerRegion ∪ upperRegion = Ioi (0 : ℝ) := by
    unfold lowerRegion upperRegion
    rw [Ioc_union_Ioi (le_max_right (0 : ℝ) split), min_eq_left split_pos.le]
  have hd := hlo.trans hdl
  have hScale : 0 ≤ δ / cap := div_nonneg hδ cap_pos.le
  have hRL : IntegrableOn (ratioLog δ d e4) lowerRegion :=
    hRatio.mono_set (fun _ hx => hx.1)
  have hRR : IntegrableOn (ratioLog δ d e4) upperRegion :=
    hRatio.mono_set (fun _ hx => split_pos.trans hx)
  have hL : (∫ u in lowerRegion, δ / cap * endpointLog hi u) ≤
      ∫ u in lowerRegion, ratioLog δ d e4 u := by
    refine setIntegral_mono_on (hLeft.const_mul _) hRL measurableSet_Ioc ?_
    intro u hu
    exact (mul_le_mul_of_nonneg_left (endpointLog_lower_mono hd hdh hu.1 hu.2) hScale).trans
      (log_ratio_lower hδ hcap hd he4 hu.1)
  have hR : (∫ u in upperRegion, δ / cap * endpointLog lo u) ≤
      ∫ u in upperRegion, ratioLog δ d e4 u := by
    refine setIntegral_mono_on (hRight.const_mul _) hRR measurableSet_Ioi ?_
    intro u hu
    exact (mul_le_mul_of_nonneg_left (endpointLog_upper_mono hlo hdl hu.le) hScale).trans
      (log_ratio_lower hδ hcap hd he4 (split_pos.trans hu))
  have hDisjoint : Disjoint lowerRegion upperRegion := Ioc_disjoint_Ioi le_rfl
  have hMeasurable : MeasurableSet upperRegion := measurableSet_Ioi
  unfold intervalFloor
  rw [← hs, setIntegral_union hDisjoint hMeasurable hRL hRR, mul_add]
  rw [integral_const_mul] at hL hR
  exact add_le_add hL hR

/-- The four explicit scalar inequalities supplied by the interval replay. -/
structure FourIntegralFloors : Prop where
  first  : floorNats < intervalFloor cut0 cut1
  second : floorNats < intervalFloor cut1 cut2
  third  : floorNats < intervalFloor cut2 cut3
  fourth : floorNats < intervalFloor cut3 cut4

theorem determinant_partition {d : ℝ} (hlo : cut0 ≤ d) (hhi : d ≤ cut4) :
    d ∈ Icc cut0 cut1 ∨ d ∈ Icc cut1 cut2 ∨ d ∈ Icc cut2 cut3 ∨ d ∈ Icc cut3 cut4 := by
  by_cases h1 : d ≤ cut1
  · exact Or.inl ⟨hlo, h1⟩
  by_cases h2 : d ≤ cut2
  · exact Or.inr (Or.inl ⟨(lt_of_not_ge h1).le, h2⟩)
  by_cases h3 : d ≤ cut3
  · exact Or.inr (Or.inr (Or.inl ⟨(lt_of_not_ge h2).le, h3⟩))
  exact Or.inr (Or.inr (Or.inr ⟨(lt_of_not_ge h3).le, hhi⟩))

private theorem strict_integral_on_interval {δ d e4 lo hi : ℝ}
    (hδ : 0 < δ) (hcap : δ ≤ cap) (he4 : 0 ≤ e4)
    (hlo : 0 ≤ lo) (hd : d ∈ Icc lo hi)
    (hFloor : floorNats < intervalFloor lo hi) :
    δ / 1000 < ∫ u in Ioi 0, ratioLog δ d e4 u := by
  have hRatio := ratioLog_integrable hδ.le hcap (hlo.trans hd.1) he4
  have hLeft := (endpointLog_integrable (hlo.trans (hd.1.trans hd.2))).mono_set
    (show lowerRegion ⊆ Ioi 0 from fun _ hu => hu.1)
  have hRight := (endpointLog_integrable hlo).mono_set
    (show upperRegion ⊆ Ioi 0 from fun _ hu => split_pos.trans hu)
  have h := mul_lt_mul_of_pos_left hFloor (div_pos hδ cap_pos)
  have hScale : δ / cap * floorNats = δ / 1000 := by
    unfold cap floorNats
    ring
  rw [hScale] at h
  exact h.trans_le
    (integral_lower_on_interval hδ.le hcap he4 hlo hd.1 hd.2 hRatio hLeft hRight)

/-- The all-input scalar determinant integral is strictly positive above
the stated floor for mixed inputs, conditional on the four external floors. -/
theorem registered_integral_lower {δ d e4 : ℝ}
    (hδ : 0 < δ) (hcap : δ ≤ cap) (he4 : 0 ≤ e4)
    (hlo : cut0 ≤ d) (hhi : d ≤ cut4)
    (hFloors : FourIntegralFloors) :
    δ / 1000 < ∫ u in Ioi 0, ratioLog δ d e4 u := by
  rcases determinant_partition hlo hhi with h | h | h | h
  · exact strict_integral_on_interval hδ hcap he4 (by norm_num [cut0])
      h hFloors.first
  · exact strict_integral_on_interval hδ hcap he4 (by norm_num [cut1])
      h hFloors.second
  · exact strict_integral_on_interval hδ hcap he4 (by norm_num [cut2])
      h hFloors.third
  · exact strict_integral_on_interval hδ hcap he4 (by norm_num [cut3])
      h hFloors.fourth

/-- To use the reduction on actual output entropies, supply their spectral
determinant-integral representation in nats. The physical coefficient and
determinant identities instantiate the scalar inputs of this theorem. -/
theorem registered_entropy_gap_lower {δ d e4 entropyE entropyB : ℝ}
    (hδ : 0 < δ) (hcap : δ ≤ cap) (he4 : 0 ≤ e4)
    (hlo : cut0 ≤ d) (hhi : d ≤ cut4)
    (hFloors : FourIntegralFloors)
    (hEntropy : entropyE - entropyB = ∫ u in Ioi 0, ratioLog δ d e4 u) :
    δ / 1000 < entropyE - entropyB := by
  rw [hEntropy]
  exact registered_integral_lower hδ hcap he4 hlo hhi hFloors

end
end PrivacyReduction

#print axioms PrivacyReduction.log_ratio_lower
#print axioms PrivacyReduction.endpointLog_lower_mono
#print axioms PrivacyReduction.endpointLog_upper_mono
#print axioms PrivacyReduction.ratioLog_integrable
#print axioms PrivacyReduction.endpointLog_integrable
#print axioms PrivacyReduction.integral_lower_on_interval
#print axioms PrivacyReduction.determinant_partition
#print axioms PrivacyReduction.registered_integral_lower
#print axioms PrivacyReduction.registered_entropy_gap_lower
