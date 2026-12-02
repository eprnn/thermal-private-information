import PrivacyChannel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Spectra of the physical pure-input marginals

The coefficient matrix has receiver rows and environment columns. The
environment partial trace is the transpose of the column Gram matrix.
The transpose has the same characteristic polynomial, including root
multiplicities. This gives entropy equality even when either marginal loses
rank. Entropy is expressed in nats.
-/

set_option autoImplicit false

namespace PrivacySpectra

noncomputable section

open scoped BigOperators ComplexOrder Matrix
open Polynomial

abbrev Qubit := Fin 2
abbrev Env := Fin 4
abbrev KrausFamily := Env → Matrix Qubit Qubit ℂ
abbrev Coefficients := Matrix Qubit Env ℂ

/-- The reduced receiver matrix of a pure state with coefficient matrix `A`. -/
def pureReceiver (A : Coefficients) : Matrix Qubit Qubit ℂ :=
  fun i j => ∑ e : Env, A i e * star (A j e)

/-- The reduced environment matrix of the same state, in the physical environment basis. -/
def pureEnvironment (A : Coefficients) : Matrix Env Env ℂ :=
  fun e f => ∑ i : Qubit, A i e * star (A i f)

theorem pureReceiver_eq_gram (A : Coefficients) : pureReceiver A = A * Aᴴ := by
  ext i j
  simp [pureReceiver, Matrix.mul_apply]

theorem pureEnvironment_eq_gram_transpose (A : Coefficients) :
    pureEnvironment A = (Aᴴ * A)ᵀ := by
  ext e f
  simp [pureEnvironment, Matrix.mul_apply, mul_comm]

theorem pureReceiver_posSemidef (A : Coefficients) : (pureReceiver A).PosSemidef := by
  rw [pureReceiver_eq_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose A

theorem pureEnvironment_posSemidef (A : Coefficients) :
    (pureEnvironment A).PosSemidef := by
  rw [pureEnvironment_eq_gram_transpose]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).transpose

/-- The two extra environment roots are exactly zero, counting multiplicity. -/
theorem pureEnvironment_charpoly (A : Coefficients) :
    (pureEnvironment A).charpoly = X ^ 2 * (pureReceiver A).charpoly := by
  rw [pureEnvironment_eq_gram_transpose, Matrix.charpoly_transpose, pureReceiver_eq_gram]
  simpa using Matrix.charpoly_mul_comm_of_le Aᴴ A (by decide)

theorem pureEnvironment_roots (A : Coefficients) :
    (pureEnvironment A).charpoly.roots =
      2 • ({0} : Multiset ℂ) + (pureReceiver A).charpoly.roots := by
  rw [pureEnvironment_charpoly,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_X_pow]

/-- Characteristic roots mapped to the real part, with their algebraic multiplicities. -/
def realSpectrum {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Multiset ℝ :=
  M.charpoly.roots.map Complex.re

theorem realSpectrum_eq_hermitian_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    realSpectrum M = Finset.univ.val.map hM.eigenvalues := by
  rw [realSpectrum, hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  refine congrArg (fun f : n → ℝ => Finset.univ.val.map f) ?_
  funext i
  simp [Function.comp_def]

/-- The nonzero real spectrum, with multiplicity. For Hermitian matrices
this is the multiset of nonzero eigenvalues. -/
def nonzeroSpectrum {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Multiset ℝ := by
  classical
  exact (realSpectrum M).filter (· ≠ 0)

theorem pureMarginals_nonzeroSpectrum (A : Coefficients) :
    nonzeroSpectrum (pureReceiver A) = nonzeroSpectrum (pureEnvironment A) := by
  classical
  simp [nonzeroSpectrum, realSpectrum, pureEnvironment_roots, two_nsmul]

/-- Spectral entropy in nats. The zero-root summand vanishes by `Real.log_zero`. -/
def spectralEntropy {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  -((realSpectrum M).map (fun x : ℝ => x * Real.log x)).sum

/-- For a Hermitian matrix, the convention is precisely the usual eigenvalue sum. -/
theorem spectralEntropy_eq_hermitian_sum {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    spectralEntropy M = - ∑ i, hM.eigenvalues i * Real.log (hM.eigenvalues i) := by
  rw [spectralEntropy, realSpectrum_eq_hermitian_eigenvalues M hM, Multiset.map_map]
  rfl


/-- Equal trace of Hermitian matrices is equal summed eigenvalue mass. -/
theorem eigenvalues_sum_eq_trace_re {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    (∑ i, hM.eigenvalues i) = M.trace.re := by
  rw [hM.trace_eq_sum_eigenvalues]
  change (∑ i, hM.eigenvalues i) = (∑ i, (hM.eigenvalues i : ℂ)).re
  simp only [← Complex.ofReal_sum, Complex.ofReal_re]

/-- The determinant pencil is the product over the Hermitian eigenvalues,
with every multiplicity retained. -/
theorem det_pencil_eq_complex_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (t : ℂ) :
    (Matrix.scalar n t + M).det = ∏ i, (t + (hM.eigenvalues i : ℂ)) := by
  have heval := congrArg (fun p : ℂ[X] => p.eval (-t)) hM.charpoly_eq
  change M.charpoly.eval (-t) =
    (∏ i : n, (X - C (hM.eigenvalues i : ℂ))).eval (-t) at heval
  rw [Matrix.eval_charpoly, Polynomial.eval_prod] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
  have hleft : Matrix.scalar n (-t) - M = -(Matrix.scalar n t + M) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
    ring
  have hright : (∏ i : n, (-t - (hM.eigenvalues i : ℂ))) =
      (-1 : ℂ) ^ Fintype.card n * (∏ i, (t + (hM.eigenvalues i : ℂ))) := by
    simp_rw [show ∀ z : ℂ, -t - z = -(t + z) by intro z; ring]
    rw [Finset.prod_neg, Finset.card_univ]
  rw [hleft, Matrix.det_neg, hright] at heval
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heval

/-- Real pencil form for the logarithmic entropy integral. -/
theorem det_pencil_re_eq_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (t : ℝ) :
    ((Matrix.scalar n (t : ℂ) + M).det).re = ∏ i, (t + hM.eigenvalues i) := by
  rw [det_pencil_eq_complex_eigenvalues M hM]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Turn an explicit real characteristic factorization into the matching entropy. -/
theorem spectralEntropy_eq_of_charpoly_factorization {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (eigenvalues : Multiset ℝ)
    (h : M.charpoly = (eigenvalues.map (fun x : ℝ => X - C (x : ℂ))).prod) :
    spectralEntropy M = -(eigenvalues.map (fun x : ℝ => x * Real.log x)).sum := by
  have hpoly : M.charpoly =
      ((eigenvalues.map (fun x : ℝ => (x : ℂ))).map (fun z : ℂ => X - C z)).prod := by
    simpa only [Multiset.map_map, Function.comp_def] using h
  rw [spectralEntropy, realSpectrum, hpoly, Polynomial.roots_multiset_prod_X_sub_C,
    Multiset.map_map]
  simp

theorem pureMarginals_entropy (A : Coefficients) :
    spectralEntropy (pureReceiver A) = spectralEntropy (pureEnvironment A) := by
  simp [spectralEntropy, realSpectrum, pureEnvironment_roots, two_nsmul]

/-- The pure input density operator `|ψ⟩⟨ψ|`. -/
def pureDensity (ψ : Qubit → ℂ) : Matrix Qubit Qubit ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Coefficients of the joint output vector `∑ₑ (Kₑ ψ) ⊗ |e⟩`. -/
def stinespringCoefficients (K : KrausFamily) (ψ : Qubit → ℂ) : Coefficients :=
  fun i e => (K e *ᵥ ψ) i

/-- Receiver map written directly as a Kraus sum. -/
def krausReceiver (K : KrausFamily) (ρ : Matrix Qubit Qubit ℂ) : Matrix Qubit Qubit ℂ :=
  ∑ e, K e * ρ * (K e)ᴴ

/-- Physical complementary output in the labeled Kraus basis. -/
def krausEnvironment (K : KrausFamily) (ρ : Matrix Qubit Qubit ℂ) : Matrix Env Env ℂ :=
  fun e f => (K e * ρ * (K f)ᴴ).trace


/-- The Kraus receiver preserves positive semidefiniteness. -/
theorem krausReceiver_posSemidef (K : KrausFamily) (ρ : Matrix Qubit Qubit ℂ)
    (hρ : ρ.PosSemidef) : (krausReceiver K ρ).PosSemidef := by
  classical
  unfold krausReceiver
  have hsum (S : Finset Env) : (∑ e ∈ S, K e * ρ * (K e)ᴴ).PosSemidef := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
    | @insert e S he ih =>
      rw [Finset.sum_insert he]
      exact (hρ.mul_mul_conjTranspose_same (K e)).add ih
  exact hsum Finset.univ

open scoped MatrixOrder in
/-- Each row of the complementary Gram factor is the flattened operator
`Kₑ B†` for a factorization `ρ = B† B`. -/
theorem krausEnvironment_posSemidef (K : KrausFamily) (ρ : Matrix Qubit Qubit ℂ)
    (hρ : ρ.PosSemidef) : (krausEnvironment K ρ).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  let F : Matrix Env (Qubit × Qubit) ℂ := fun e ij => (K e * Bᴴ) ij.1 ij.2
  have hgram : krausEnvironment K ρ = F * Fᴴ := by
    rw [hB]
    ext e f
    change (K e * (Bᴴ * B) * (K f)ᴴ).trace = (F * Fᴴ) e f
    have hmul : K e * (Bᴴ * B) * (K f)ᴴ = (K e * Bᴴ) * (K f * Bᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, F]
  rw [hgram]
  exact Matrix.posSemidef_self_mul_conjTranspose F

/-- The nonnegative determinant domain of the registered trace-one
Hermitian qubit matrix is exactly on the positive-semidefinite side. -/
theorem registered_state_posSemidef (x : ℝ) (c : ℂ)
    (hdet : 0 ≤ PrivacyChannel.inputDet x c) : (PrivacyChannel.state x c).PosSemidef := by
  let M := PrivacyChannel.state x c
  have hM : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, PrivacyChannel.state]
  have hsum : hM.eigenvalues 0 + hM.eigenvalues 1 = 1 := by
    have hs := hM.trace_eq_sum_eigenvalues
    change (PrivacyChannel.state x c).trace = _ at hs
    rw [PrivacyChannel.state_trace, Fin.sum_univ_two] at hs
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hs.symm
  have hprod : 0 ≤ hM.eigenvalues 0 * hM.eigenvalues 1 := by
    have hp := hM.det_eq_prod_eigenvalues
    change (PrivacyChannel.state x c).det = _ at hp
    rw [PrivacyChannel.input_det, Fin.prod_univ_two] at hp
    have heq : PrivacyChannel.inputDet x c = hM.eigenvalues 0 * hM.eigenvalues 1 := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_mul] using hp
    rwa [← heq]
  refine hM.posSemidef_iff_eigenvalues_nonneg.mpr (fun i => ?_)
  have h0 : 0 ≤ hM.eigenvalues 0 := by
    by_contra! h
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos h (by linarith))
  have h1 : 0 ≤ hM.eigenvalues 1 := by
    by_contra! h
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (by linarith) h)
  fin_cases i
  · exact h0
  · exact h1

theorem registered_receiver_posSemidef (ρ : PrivacyChannel.QMatrix) (hρ : ρ.PosSemidef) :
    (PrivacyChannel.receiver ρ).PosSemidef :=
  krausReceiver_posSemidef PrivacyChannel.kraus ρ hρ

theorem registered_environment_posSemidef (ρ : PrivacyChannel.QMatrix) (hρ : ρ.PosSemidef) :
    (PrivacyChannel.environment ρ).PosSemidef :=
  krausEnvironment_posSemidef PrivacyChannel.kraus ρ hρ

private theorem mul_pureDensity_mul_conjTranspose (P Q : Matrix Qubit Qubit ℂ)
    (ψ : Qubit → ℂ) :
    P * pureDensity ψ * Qᴴ = Matrix.vecMulVec (P *ᵥ ψ) (star (Q *ᵥ ψ)) := by
  rw [pureDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem krausReceiver_pure (K : KrausFamily) (ψ : Qubit → ℂ) :
    krausReceiver K (pureDensity ψ) = pureReceiver (stinespringCoefficients K ψ) := by
  ext i j
  simp [krausReceiver, pureReceiver, stinespringCoefficients, Matrix.sum_apply,
    mul_pureDensity_mul_conjTranspose, Matrix.vecMulVec_apply]

theorem krausEnvironment_pure (K : KrausFamily) (ψ : Qubit → ℂ) :
    krausEnvironment K (pureDensity ψ) = pureEnvironment (stinespringCoefficients K ψ) := by
  ext e f
  simp [krausEnvironment, pureEnvironment, stinespringCoefficients, Matrix.trace_vecMulVec,
    mul_pureDensity_mul_conjTranspose, dotProduct]

theorem krausReceiver_trace (K : KrausFamily) (hK : (∑ e, (K e)ᴴ * K e) = 1)
    (ρ : Matrix Qubit Qubit ℂ) : (krausReceiver K ρ).trace = ρ.trace := by
  rw [krausReceiver, Matrix.trace_sum]
  calc
    _ = ∑ e, (((K e)ᴴ * K e) * ρ).trace := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (((∑ e, (K e)ᴴ * K e) * ρ)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    _ = _ := by rw [hK, one_mul]

theorem krausEnvironment_trace (K : KrausFamily) (ρ : Matrix Qubit Qubit ℂ) :
    (krausEnvironment K ρ).trace = (krausReceiver K ρ).trace := by
  rw [krausReceiver, Matrix.trace_sum]
  rfl

/-- With Kraus completeness and a unit pure input, both output matrices are densities. -/
theorem krausPure_density_marginals (K : KrausFamily) (hK : (∑ e, (K e)ᴴ * K e) = 1)
    (ψ : Qubit → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (krausReceiver K (pureDensity ψ)).PosSemidef ∧
      (krausReceiver K (pureDensity ψ)).trace = 1 ∧
      (krausEnvironment K (pureDensity ψ)).PosSemidef ∧
      (krausEnvironment K (pureDensity ψ)).trace = 1 := by
  have hTrace : (krausReceiver K (pureDensity ψ)).trace = 1 := by
    rw [krausReceiver_trace K hK, pureDensity, Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  refine ⟨?_, hTrace, ?_, (krausEnvironment_trace K _).trans hTrace⟩
  · rw [krausReceiver_pure]
    exact pureReceiver_posSemidef _
  · rw [krausEnvironment_pure]
    exact pureEnvironment_posSemidef _

/-- The genuine Kraus-sum outputs share their nonzero spectrum for a pure input. -/
theorem krausPure_nonzeroSpectrum (K : KrausFamily) (ψ : Qubit → ℂ) :
    nonzeroSpectrum (krausReceiver K (pureDensity ψ)) =
      nonzeroSpectrum (krausEnvironment K (pureDensity ψ)) := by
  rw [krausReceiver_pure, krausEnvironment_pure, pureMarginals_nonzeroSpectrum]

/-- For normalized pure input and complete Kraus operators, both sides are
von Neumann entropies of the corresponding physical output states. -/
theorem krausPure_entropy (K : KrausFamily) (ψ : Qubit → ℂ) :
    spectralEntropy (krausReceiver K (pureDensity ψ)) =
      spectralEntropy (krausEnvironment K (pureDensity ψ)) := by
  rw [krausReceiver_pure, krausEnvironment_pure, pureMarginals_entropy]


/-- Trace of the rank-one pure input matrix in the usual complex norm convention. -/
theorem pureDensity_trace (ψ : Qubit → ℂ) : (pureDensity ψ).trace = star ψ ⬝ᵥ ψ := by
  rw [pureDensity, Matrix.trace_vecMulVec, dotProduct_comm]

/-- At the registered channel the environment characteristic polynomial
is the receiver polynomial with two extra zero factors. -/
theorem registered_pure_charpoly (ψ : Qubit → ℂ) :
    (PrivacyChannel.environment (pureDensity ψ)).charpoly =
      X ^ 2 * (PrivacyChannel.receiver (pureDensity ψ)).charpoly := by
  change (krausEnvironment PrivacyChannel.kraus (pureDensity ψ)).charpoly =
    X ^ 2 * (krausReceiver PrivacyChannel.kraus (pureDensity ψ)).charpoly
  rw [krausEnvironment_pure, krausReceiver_pure, pureEnvironment_charpoly]

/-- At the registered channel, the concrete receiver and environment
retain exactly the same nonzero eigenvalues on every pure vector input. -/
theorem registered_pure_nonzeroSpectrum (ψ : Qubit → ℂ) :
    nonzeroSpectrum (PrivacyChannel.receiver (pureDensity ψ)) =
      nonzeroSpectrum (PrivacyChannel.environment (pureDensity ψ)) :=
  krausPure_nonzeroSpectrum PrivacyChannel.kraus ψ

theorem registered_pure_entropy (ψ : Qubit → ℂ) :
    spectralEntropy (PrivacyChannel.receiver (pureDensity ψ)) =
      spectralEntropy (PrivacyChannel.environment (pureDensity ψ)) :=
  krausPure_entropy PrivacyChannel.kraus ψ

/-- The registered pure-vector statement concerns physical density matrices
when the input vector has unit norm. -/
theorem registered_pure_density_marginals (ψ : Qubit → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (PrivacyChannel.receiver (pureDensity ψ)).PosSemidef ∧
      (PrivacyChannel.receiver (pureDensity ψ)).trace = 1 ∧
      (PrivacyChannel.environment (pureDensity ψ)).PosSemidef ∧
      (PrivacyChannel.environment (pureDensity ψ)).trace = 1 :=
  krausPure_density_marginals PrivacyChannel.kraus PrivacyChannel.kraus_tracePreserving ψ hψ

/-- Every determinant-zero state of the registered parametrization is a
unit-vector projector, including the endpoint with a zero ground population. -/
theorem registered_state_pureDensity (x : ℝ) (c : ℂ)
    (hdet : PrivacyChannel.inputDet x c = 0) :
    ∃ ψ : Qubit → ℂ, PrivacyChannel.state x c = pureDensity ψ ∧ star ψ ⬝ᵥ ψ = 1 := by
  have hn : Complex.normSq c = x * (1 - x) := (sub_eq_zero.mp hdet).symm
  have hpos : 0 ≤ x * (1 - x) := hn ▸ Complex.normSq_nonneg c
  have hx : x ≤ 1 := by
    by_contra! h
    exact (not_lt_of_ge hpos) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  suffices h : ∃ ψ : Qubit → ℂ, PrivacyChannel.state x c = pureDensity ψ by
    obtain ⟨ψ, hψ⟩ := h
    exact ⟨ψ, hψ, by rw [← pureDensity_trace, ← hψ, PrivacyChannel.state_trace]⟩
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    have hc : c = 0 := Complex.normSq_eq_zero.mp (by simpa using hn)
    refine ⟨![0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PrivacyChannel.state, pureDensity, Matrix.vecMulVec_apply, hc]
  · let a : ℂ := (Real.sqrt (1 - x) : ℝ)
    have hstar : star a = a := by simp [a]
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr h)).ne'
    have hsq : a ^ 2 = 1 - (x : ℂ) := by
      simp only [a, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h.le),
        Complex.ofReal_sub, Complex.ofReal_one]
    have hc : c * star c = (x : ℂ) * (1 - (x : ℂ)) := by
      rw [Complex.star_def, Complex.mul_conj, hn, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
    refine ⟨![a, star c / a], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PrivacyChannel.state, pureDensity, Matrix.vecMulVec_apply, hstar]
    · simpa only [pow_two] using hsq.symm
    · field_simp
    · field_simp
    · field_simp
      change (x : ℂ) * a ^ 2 = star c * c
      rw [mul_comm (star c) c, hc, hsq]

/-- The pure boundary of the registered full-state parametrization has
equal nonzero spectra and equal forward entropies. -/
theorem registered_boundary_spectra_entropy (x : ℝ) (c : ℂ)
    (hdet : PrivacyChannel.inputDet x c = 0) :
    nonzeroSpectrum (PrivacyChannel.receiver (PrivacyChannel.state x c)) =
      nonzeroSpectrum (PrivacyChannel.environment (PrivacyChannel.state x c)) ∧
    spectralEntropy (PrivacyChannel.receiver (PrivacyChannel.state x c)) =
      spectralEntropy (PrivacyChannel.environment (PrivacyChannel.state x c)) := by
  obtain ⟨ψ, hψ, _⟩ := registered_state_pureDensity x c hdet
  rw [hψ]
  exact ⟨registered_pure_nonzeroSpectrum ψ, registered_pure_entropy ψ⟩

end

end PrivacySpectra

#print axioms PrivacySpectra.pureEnvironment_charpoly
#print axioms PrivacySpectra.pureEnvironment_roots
#print axioms PrivacySpectra.realSpectrum_eq_hermitian_eigenvalues
#print axioms PrivacySpectra.spectralEntropy_eq_hermitian_sum
#print axioms PrivacySpectra.spectralEntropy_eq_of_charpoly_factorization
#print axioms PrivacySpectra.krausPure_density_marginals
#print axioms PrivacySpectra.krausPure_nonzeroSpectrum
#print axioms PrivacySpectra.krausPure_entropy
#print axioms PrivacySpectra.registered_pure_nonzeroSpectrum
#print axioms PrivacySpectra.registered_pure_entropy
#print axioms PrivacySpectra.registered_pure_density_marginals
#print axioms PrivacySpectra.registered_state_pureDensity
#print axioms PrivacySpectra.registered_boundary_spectra_entropy
#print axioms PrivacySpectra.registered_pure_charpoly
#print axioms PrivacySpectra.det_pencil_eq_complex_eigenvalues
#print axioms PrivacySpectra.det_pencil_re_eq_eigenvalues
#print axioms PrivacySpectra.krausReceiver_posSemidef
#print axioms PrivacySpectra.krausEnvironment_posSemidef
#print axioms PrivacySpectra.registered_receiver_posSemidef
#print axioms PrivacySpectra.registered_environment_posSemidef
#print axioms PrivacySpectra.registered_state_posSemidef
#print axioms PrivacySpectra.eigenvalues_sum_eq_trace_re
