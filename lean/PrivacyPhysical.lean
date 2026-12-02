import PrivacyWitness
import PrivacyReduction
import PrivacyEntropyIntegral

/-! The physical density-matrix formulation at the registered thermal point. -/

set_option autoImplicit false

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix

namespace PrivacyPhysical

noncomputable section

open PrivacyChannel

/-- A qubit density operator in the computational basis. -/
def IsDensity (ρ : QMatrix) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Every physical input has a real population and an arbitrary complex coherence
    constrained by its determinant. -/
theorem density_coordinates {ρ : QMatrix} (hρ : IsDensity ρ) :
    ∃ (x : ℝ) (c : ℂ), ρ = state x c ∧ 0 ≤ inputDet x c := by
  let x := (ρ 1 1).re
  let c := ρ 0 1
  have herm := hρ.1.isHermitian
  have h11 : (x : ℂ) = ρ 1 1 :=
    herm.coe_re_apply_self 1
  have h10 : star c = ρ 1 0 := herm.apply 1 0
  have ht := hρ.2
  rw [Matrix.trace_fin_two, ← h11] at ht
  have h00 : ρ 0 0 = 1 - (x : ℂ) := eq_sub_of_add_eq ht
  have hstate : ρ = state x c := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · rfl
    · exact h10.symm
    · exact h11.symm
  have hdet := hρ.1.det_nonneg
  rw [hstate, input_det] at hdet
  exact ⟨x, c, hstate, (Complex.nonneg_iff.mp hdet).1⟩


open PrivacySpectra

/-- Constant term in the environment pencil at input determinant δ. -/
def environmentConstant (δ : ℝ) : ℝ := jumpProduct ^ 2 * δ ^ 2

/-- Forward coherent information in nats. -/
def coherentInformation (ρ : QMatrix) : ℝ :=
  spectralEntropy (receiver ρ) - spectralEntropy (environment ρ)

/-- The extra zero eigenvalues account for the difference between the two
output dimensions. -/
private def padReceiver (s : PrivacyChannel.Qubit → ℝ) : PrivacyChannel.Env → ℝ := ![s 0, s 1, 0, 0]

private theorem padReceiver_nonneg {s : PrivacyChannel.Qubit → ℝ} (hs : ∀ i, 0 ≤ s i) :
    ∀ i, 0 ≤ padReceiver s i := by
  intro i
  fin_cases i <;> simp [padReceiver, hs]

private theorem padReceiver_sum (s : PrivacyChannel.Qubit → ℝ) :
    ∑ i, padReceiver s i = ∑ i, s i := by
  simp [Fin.sum_univ_succ, padReceiver]

private theorem padReceiver_entropy (s : PrivacyChannel.Qubit → ℝ) :
    PrivacyEntropyIntegral.spectrumEntropy (padReceiver s) =
      - ∑ i, s i * Real.log (s i) := by
  simp [PrivacyEntropyIntegral.spectrumEntropy, Fin.sum_univ_succ, padReceiver]

private theorem padReceiver_prod (s : PrivacyChannel.Qubit → ℝ) (u : ℝ) :
    (∏ i, (u + padReceiver s i)) = u ^ 2 * ∏ i, (u + s i) := by
  simp [Fin.prod_univ_succ, padReceiver]
  ring

/-- The physical entropy gap is the integral of the fixed-point pencil ratio. -/
theorem entropy_gap_integral (x : ℝ) (c : ℂ)
    (hB : (receiver (state x c)).PosSemidef)
    (hE : (environment (state x c)).PosSemidef) :
    spectralEntropy (environment (state x c)) - spectralEntropy (receiver (state x c)) =
      ∫ u in Ioi 0, PrivacyReduction.ratioLog (inputDet x c) (receiverDet x c)
        (environmentConstant (inputDet x c)) u := by
  let δ := inputDet x c
  let d := receiverDet x c
  let e₄ := environmentConstant δ
  let eve := hE.isHermitian.eigenvalues
  let bob := hB.isHermitian.eigenvalues
  let num := fun u : ℝ => u ^ 4 + u ^ 3 + (d - PrivacyReduction.a * δ) * u ^ 2 +
    PrivacyReduction.k * δ * u + e₄
  let den := fun u : ℝ => u ^ 2 * PrivacyReduction.q d u
  have htrace : ∑ i, eve i = ∑ i, padReceiver bob i := by
    rw [padReceiver_sum, eigenvalues_sum_eq_trace_re, eigenvalues_sum_eq_trace_re,
      receiver_trace, environment_trace]
  have hnum : ∀ u > 0, num u = ∏ i, (u + eve i) := by
    intro u _
    have hp := congrArg Complex.re (environment_pencil x c (u : ℂ))
    rw [det_pencil_re_eq_eigenvalues _ hE.isHermitian u] at hp
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.ofReal_re, num, δ, d, e₄, eve, environmentConstant,
      jumpProduct, determinantGap, PrivacyReduction.k, PrivacyReduction.a] using hp.symm
  have hden : ∀ u > 0, den u = ∏ i, (u + padReceiver bob i) := by
    intro u _
    have hp := congrArg Complex.re (receiver_pencil x c (u : ℂ))
    rw [det_pencil_re_eq_eigenvalues _ hB.isHermitian u] at hp
    rw [padReceiver_prod]
    change u ^ 2 * PrivacyReduction.q d u = u ^ 2 * ∏ i, (u + bob i)
    congr 1
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re, den, d,
      bob, PrivacyReduction.q] using hp.symm
  rw [spectralEntropy_eq_hermitian_sum _ hE.isHermitian,
    spectralEntropy_eq_hermitian_sum _ hB.isHermitian, ← padReceiver_entropy bob]
  exact PrivacyEntropyIntegral.entropy_sub_eq_integral_of_factorizations eve (padReceiver bob)
    num den hE.eigenvalues_nonneg (padReceiver_nonneg hB.eigenvalues_nonneg) htrace hnum hden

/-- For a strictly positive input determinant, the environmental entropy
exceeds the receiver entropy by more than the input determinant over 1000. -/
theorem mixed_coherentInformation_lt (floors : PrivacyReduction.FourIntegralFloors)
    {x : ℝ} {c : ℂ} (hρ : IsDensity (state x c)) (hδ : 0 < inputDet x c) :
    coherentInformation (state x c) < -(inputDet x c / 1000) := by
  obtain ⟨_, hcap, hlo, hhi⟩ := determinant_ranges x c hδ.le
  have he₄ : 0 ≤ environmentConstant (inputDet x c) := by
    unfold environmentConstant
    positivity
  have h := PrivacyReduction.registered_entropy_gap_lower hδ hcap he₄ hlo hhi floors
    (entropy_gap_integral x c (registered_receiver_posSemidef _ hρ.1)
      (registered_environment_posSemidef _ hρ.1))
  unfold coherentInformation
  linarith

/-- Zero is attained by a physical state and is an upper bound over all physical
qubit inputs, conditional on the four registered scalar floors. -/
theorem maximum_coherentInformation_eq_zero (floors : PrivacyReduction.FourIntegralFloors) :
    (∀ ρ : QMatrix, IsDensity ρ → coherentInformation ρ ≤ 0) ∧
      ∃ ρ : QMatrix, IsDensity ρ ∧ coherentInformation ρ = 0 := by
  constructor
  · intro ρ hρ
    obtain ⟨x, c, rfl, hδ⟩ := density_coordinates hρ
    rcases hδ.eq_or_lt with hzero | hpos
    · have h := (registered_boundary_spectra_entropy x c hzero.symm).2
      exact (sub_eq_zero.mpr h).le
    · exact (mixed_coherentInformation_lt floors hρ hpos).le.trans
        (neg_nonpos.mpr (div_nonneg hpos.le (by norm_num)))
  · refine ⟨state 0 0, PrivacyWitness.diagonal_state_valid (by norm_num) (by norm_num), ?_⟩
    exact sub_eq_zero.mpr
      (registered_boundary_spectra_entropy 0 0 (by simp [inputDet])).2

/-- Conditional zero maximum forward coherent information and an unconditional
physical two-letter private-information witness in bits. -/
theorem fixed_point_witness (floors : PrivacyReduction.FourIntegralFloors) :
    ((∀ ρ : QMatrix, IsDensity ρ → coherentInformation ρ ≤ 0) ∧
      ∃ ρ : QMatrix, IsDensity ρ ∧ coherentInformation ρ = 0) ∧
      (212 / 100000 : ℝ) < PrivacyWitness.physicalPrivateGap (9 / 100) (91 / 100) :=
  ⟨maximum_coherentInformation_eq_zero floors, PrivacyWitness.physicalPrivateGap_gt_00212⟩

end
end PrivacyPhysical

#print axioms PrivacyPhysical.density_coordinates
#print axioms PrivacyPhysical.entropy_gap_integral
#print axioms PrivacyPhysical.mixed_coherentInformation_lt
#print axioms PrivacyPhysical.maximum_coherentInformation_eq_zero
#print axioms PrivacyPhysical.fixed_point_witness
