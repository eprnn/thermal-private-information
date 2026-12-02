import Mathlib

/-! Literal Kraus operators and output spectral coefficients at the fixed point. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Matrix
open scoped BigOperators Matrix

namespace PrivacyChannel

noncomputable section

abbrev Qubit := Fin 2
abbrev Env := Fin 4
abbrev QMatrix := Matrix Qubit Qubit ℂ

def damping : ℝ := 49 / 100
def excitation : ℝ := 1 / 100
def survival : ℝ := 51 / 100
def up : ℝ := 49 / 10000
def down : ℝ := 4851 / 10000
def jumpProduct : ℝ := 237699 / 100000000
def determinantFloor : ℝ := 4851 / 1000000
def determinantGap : ℝ := 2475398 / 100000000

def state (x : ℝ) (c : ℂ) : QMatrix := !![1 - (x : ℂ), c; star c, (x : ℂ)]

private def g : ℂ := (Real.sqrt (99 / 100) : ℝ)
private def q : ℂ := (Real.sqrt (51 / 100) : ℝ)

private theorem g_sq : g ^ 2 = (99 / 100 : ℂ) := by
  unfold g
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem q_sq : q ^ 2 = (51 / 100 : ℂ) := by
  unfold q
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp] private theorem star_g : star g = g := by simp [g]
@[simp] private theorem star_q : star q = q := by simp [q]

/-- In the registered order, the two diagonal operators interleave the
downward and upward jumps. The radicals at 1/100 and 49/100 are simplified. -/
def kraus : Env → QMatrix :=
  ![!![g, 0; 0, g * q], !![0, (7 / 10) * g; 0, 0],
    !![q / 10, 0; 0, 1 / 10], !![0, 0; 7 / 100, 0]]

/-- Unsimplified Kraus representation of the registered thermal channel. -/
def registeredKraus : Env → QMatrix :=
  ![!![(Real.sqrt (1 - excitation) : ℝ), 0;
        0, (Real.sqrt (1 - excitation) : ℝ) * (Real.sqrt (1 - damping) : ℝ)],
    !![0, (Real.sqrt ((1 - excitation) * damping) : ℝ); 0, 0],
    !![(Real.sqrt excitation : ℝ) * (Real.sqrt (1 - damping) : ℝ), 0;
        0, (Real.sqrt excitation : ℝ)],
    !![0, 0; (Real.sqrt (excitation * damping) : ℝ), 0]]

theorem kraus_eq_registered : kraus = registeredKraus := by
  have rootP : Real.sqrt (49 / 100) = 7 / 10 := by
    rw [show (49 / 100 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have rootNu : Real.sqrt (1 / 100) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd : (1 - (1 / 100 : ℝ)) = 99 / 100 := by norm_num
  have hp : (1 - (49 / 100 : ℝ)) = 51 / 100 := by norm_num
  have hg : (Real.sqrt (1 - excitation) : ℂ) = g := by rw [excitation, hd, g]
  have hq : (Real.sqrt (1 - damping) : ℂ) = q := by rw [damping, hp, q]
  have hn : (Real.sqrt excitation : ℂ) = (1 / 10 : ℂ) := by
    rw [excitation, rootNu]
    norm_num
  have hdown : (Real.sqrt ((1 - excitation) * damping) : ℂ) = (7 / 10) * g := by
    rw [excitation, damping, hd, Real.sqrt_mul (by norm_num), rootP, g]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hup : (Real.sqrt (excitation * damping) : ℂ) = (7 / 100 : ℂ) := by
    rw [excitation, damping, Real.sqrt_mul (by norm_num), rootNu, rootP]
    norm_num
  funext k
  fin_cases k
  · change !![g, 0; 0, g * q] =
      !![(Real.sqrt (1 - excitation) : ℂ), 0;
        0, (Real.sqrt (1 - excitation) : ℂ) * (Real.sqrt (1 - damping) : ℂ)]
    rw [hg, hq]
  · change !![0, (7 / 10) * g; 0, 0] =
      !![0, (Real.sqrt ((1 - excitation) * damping) : ℂ); 0, 0]
    rw [hdown]
  · change !![q / 10, 0; 0, 1 / 10] =
      !![(Real.sqrt excitation : ℂ) * (Real.sqrt (1 - damping) : ℂ), 0;
        0, (Real.sqrt excitation : ℂ)]
    rw [hn, hq]
    congr 2
    ring
  · change !![0, 0; 7 / 100, 0] = !![0, 0; (Real.sqrt (excitation * damping) : ℂ), 0]
    rw [hup]

def receiver (ρ : QMatrix) : QMatrix := ∑ i : Env, kraus i * ρ * (kraus i)ᴴ

/-- The full complementary output. Both jump sectors are retained. -/
def environment (ρ : QMatrix) : Matrix Env Env ℂ :=
  fun i j => trace (kraus i * ρ * (kraus j)ᴴ)

private theorem qubit_mul (A B : QMatrix) (i j : Qubit) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem kraus_tracePreserving : (∑ i : Env, (kraus i)ᴴ * kraus i) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sum_apply, Fin.sum_univ_succ, qubit_mul, conjTranspose_apply,
      kraus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    simp <;> ring_nf <;> norm_num [g_sq, q_sq]

theorem receiver_trace (ρ : QMatrix) : trace (receiver ρ) = trace ρ := by
  calc
    trace (receiver ρ) = ∑ i : Env, trace ((kraus i)ᴴ * kraus i * ρ) := by
      rw [receiver, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Matrix.trace_mul_cycle _ _ _
    _ = trace ((∑ i : Env, (kraus i)ᴴ * kraus i) * ρ) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = _ := by rw [kraus_tracePreserving, one_mul]

theorem environment_trace (ρ : QMatrix) : trace (environment ρ) = trace ρ := by
  calc
    trace (environment ρ) = trace (receiver ρ) := by
      rw [receiver, Matrix.trace_sum]
      rfl
    _ = _ := receiver_trace ρ

theorem state_trace (x : ℝ) (c : ℂ) : trace (state x c) = 1 := by
  simp [state, trace, diag, Fin.sum_univ_two]

def receiverPopulation (x : ℝ) : ℝ := survival * x + up
def inputDet (x : ℝ) (c : ℂ) : ℝ := x * (1 - x) - Complex.normSq c
def receiverDet (x : ℝ) (c : ℂ) : ℝ :=
  receiverPopulation x * (1 - receiverPopulation x) - survival * Complex.normSq c

theorem receiver_entries (x : ℝ) (c : ℂ) :
    receiver (state x c) = !![
      1 - (receiverPopulation x : ℂ), q * c;
      q * star c, (receiverPopulation x : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [receiver, state, Matrix.sum_apply, Fin.sum_univ_succ, qubit_mul, conjTranspose_apply,
      kraus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      receiverPopulation, survival, up] <;>
    simp <;> ring_nf <;> norm_num [g_sq, q_sq] <;> ring

private def m : ℂ := g * q

private theorem m_sq : m ^ 2 = (5049 / 10000 : ℂ) := by
  rw [m, mul_pow, g_sq, q_sq]
  norm_num

private def complementEntries (r x z w : ℂ) : Matrix Env Env ℂ :=
  !![(99 / 100) * (1 - x + (51 / 100) * x), (693 / 1000) * z, r / 10, (7 / 100) * r * w;
     (693 / 1000) * w, (4851 / 10000) * x, (7 / 100) * r * w, 0;
     r / 10, (7 / 100) * r * z, (1 / 100) * ((51 / 100) * (1 - x) + x), (7 / 1000) * w;
     (7 / 100) * r * z, 0, (7 / 1000) * z, (49 / 10000) * (1 - x)]

private theorem environment_entries (x : ℝ) (c : ℂ) :
    environment (state x c) = complementEntries m (x : ℂ) c (star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [environment, state, kraus, complementEntries, trace, diag, Fin.sum_univ_two,
      qubit_mul, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, m] <;>
    simp <;> ring_nf <;> norm_num [g_sq, q_sq] <;> ring

theorem input_det (x : ℝ) (c : ℂ) : (state x c).det = (inputDet x c : ℂ) := by
  rw [state, Matrix.det_fin_two_of, show c * star c = (Complex.normSq c : ℂ) from
    Complex.mul_conj c]
  simp [inputDet]
  ring

theorem receiver_det (x : ℝ) (c : ℂ) :
    (receiver (state x c)).det = (receiverDet x c : ℂ) := by
  rw [receiver_entries, Matrix.det_fin_two_of]
  have h : q * c * (q * star c) = (51 / 100 : ℂ) * (Complex.normSq c : ℂ) := by
    rw [show q * c * (q * star c) = q ^ 2 * (c * star c) by ring, q_sq]
    congr 1
    exact Complex.mul_conj c
  rw [h]
  simp [receiverDet, survival]
  ring

theorem receiverDet_expansion (x : ℝ) (c : ℂ) :
    receiverDet x c =
      survival * inputDet x c + survival * damping * (x - excitation) ^ 2 +
        determinantFloor := by
  unfold receiverDet receiverPopulation survival up inputDet damping excitation determinantFloor
  ring

theorem determinant_ranges (x : ℝ) (c : ℂ) (h : 0 ≤ inputDet x c) :
    0 ≤ inputDet x c ∧ inputDet x c ≤ 1 / 4 ∧
      determinantFloor ≤ receiverDet x c ∧ receiverDet x c ≤ 1 / 4 := by
  have hc := Complex.normSq_nonneg c
  refine ⟨h, ?_, ?_, ?_⟩
  · unfold inputDet
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [receiverDet_expansion]
    have hs : 0 ≤ survival := by norm_num [survival]
    have hp : 0 ≤ damping := by norm_num [damping]
    linarith [mul_nonneg hs h, mul_nonneg (mul_nonneg hs hp) (sq_nonneg (x - excitation))]
  · unfold receiverDet
    have hs : 0 ≤ survival := by norm_num [survival]
    nlinarith [sq_nonneg (receiverPopulation x - 1 / 2), mul_nonneg hs hc]

theorem receiver_diagonal (x : ℝ) :
    receiver (state x 0) = Matrix.diagonal ![
      1 - (receiverPopulation x : ℂ), (receiverPopulation x : ℂ)] := by
  rw [receiver_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem receiver_pencil (x : ℝ) (c t : ℂ) :
    (Matrix.scalar Qubit t + receiver (state x c)).det =
      t ^ 2 + t + (receiverDet x c : ℂ) := by
  rw [receiver_entries, Matrix.det_fin_two, Matrix.scalar_apply]
  have h : q * c * (q * star c) = (51 / 100 : ℂ) * (Complex.normSq c : ℂ) := by
    rw [show q * c * (q * star c) = q ^ 2 * (c * star c) by ring, q_sq]
    congr 1
    exact Complex.mul_conj c
  simp only [Matrix.add_apply, Matrix.diagonal_apply,
    if_neg (show (0 : Qubit) ≠ 1 by decide), if_neg (show (1 : Qubit) ≠ 0 by decide),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  rw [h]
  simp [receiverDet, survival]
  ring

private theorem det_four_expansion (A : Matrix Env Env ℂ) :
    A.det =
      A 0 0 * (!![A 1 1, A 1 2, A 1 3; A 2 1, A 2 2, A 2 3; A 3 1, A 3 2, A 3 3]).det -
      A 0 1 * (!![A 1 0, A 1 2, A 1 3; A 2 0, A 2 2, A 2 3; A 3 0, A 3 2, A 3 3]).det +
      A 0 2 * (!![A 1 0, A 1 1, A 1 3; A 2 0, A 2 1, A 2 3; A 3 0, A 3 1, A 3 3]).det -
      A 0 3 * (!![A 1 0, A 1 1, A 1 2; A 2 0, A 2 1, A 2 2; A 3 0, A 3 1, A 3 2]).det := by
  have h₀ : A.submatrix Fin.succ (Fin.succAbove (0 : Env)) =
      !![A 1 1, A 1 2, A 1 3; A 2 1, A 2 2, A 2 3; A 3 1, A 3 2, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₁ : A.submatrix Fin.succ (Fin.succAbove (1 : Env)) =
      !![A 1 0, A 1 2, A 1 3; A 2 0, A 2 2, A 2 3; A 3 0, A 3 2, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₂ : A.submatrix Fin.succ (Fin.succAbove (2 : Env)) =
      !![A 1 0, A 1 1, A 1 3; A 2 0, A 2 1, A 2 3; A 3 0, A 3 1, A 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₃ : A.submatrix Fin.succ (Fin.succAbove (3 : Env)) =
      !![A 1 0, A 1 1, A 1 2; A 2 0, A 2 1, A 2 2; A 3 0, A 3 1, A 3 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-1 : ℂ) ^ 0 * A 0 0 * (A.submatrix Fin.succ (Fin.succAbove (0 : Env))).det +
      ((-1 : ℂ) ^ 1 * A 0 1 * (A.submatrix Fin.succ (Fin.succAbove (1 : Env))).det +
      ((-1 : ℂ) ^ 2 * A 0 2 * (A.submatrix Fin.succ (Fin.succAbove (2 : Env))).det +
      ((-1 : ℂ) ^ 3 * A 0 3 * (A.submatrix Fin.succ (Fin.succAbove (3 : Env))).det + 0)))) = _
  rw [h₀, h₁, h₂, h₃]
  ring

private theorem det_three_entries (a b c d e f g₁ h i : ℂ) :
    (!![a, b, c; d, e, f; g₁, h, i]).det =
      a * e * i - a * f * h - b * d * i + b * f * g₁ + c * d * h - c * e * g₁ :=
  Matrix.det_fin_three _

private theorem det_sparse (a b c d e f g₁ h i j k l m₁ n : ℂ) :
    (!![a, b, c, d; e, f, g₁, 0; h, i, j, k; l, 0, m₁, n]).det =
      a * (f * (j * n - k * m₁) - g₁ * i * n) -
        b * (e * (j * n - k * m₁) - g₁ * (h * n - k * l)) +
        c * (e * i * n - f * (h * n - k * l)) -
        d * (e * i * m₁ - f * (h * m₁ - j * l) - g₁ * i * l) := by
  rw [det_four_expansion]
  change a * (!![f, g₁, 0; i, j, k; 0, m₁, n]).det -
      b * (!![e, g₁, 0; h, j, k; l, m₁, n]).det +
      c * (!![e, f, 0; h, i, k; l, 0, n]).det -
      d * (!![e, f, g₁; h, i, j; l, 0, m₁]).det = _
  simp only [det_three_entries]
  ring

private theorem complement_pencil_algebra (r x z w t : ℂ) (hr : r ^ 2 = 5049 / 10000) :
    let b₁ := (51 / 100 : ℂ) * x + 49 / 10000
    let D := b₁ * (1 - b₁) - (51 / 100 : ℂ) * (z * w)
    let δ := x * (1 - x) - z * w
    (Matrix.scalar Env t + complementEntries r x z w).det =
      t ^ 4 + t ^ 3 + (D - (2475398 / 100000000 : ℂ) * δ) * t ^ 2 +
        (237699 / 100000000 : ℂ) * δ * t + (237699 / 100000000 : ℂ) ^ 2 * δ ^ 2 := by
  dsimp only
  have hentries : Matrix.scalar Env t + complementEntries r x z w =
      !![t + (99 / 100) * (1 - x + (51 / 100) * x), (693 / 1000) * z, r / 10, (7 / 100) * r * w;
        (693 / 1000) * w, t + (4851 / 10000) * x, (7 / 100) * r * w, 0;
        r / 10, (7 / 100) * r * z, t + (1 / 100) * ((51 / 100) * (1 - x) + x), (7 / 1000) * w;
        (7 / 100) * r * z, 0, (7 / 1000) * z, t + (49 / 10000) * (1 - x)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, complementEntries]
  rw [hentries, det_sparse]
  ring_nf
  have hr₄ : r ^ 4 = (5049 / 10000 : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hr]
  norm_num [hr, hr₄]
  ring

/-- Every characteristic coefficient comes from the full four-Kraus complement.
The identity holds for arbitrary complex coherence, including the pure boundary. -/
theorem environment_pencil (x : ℝ) (c t : ℂ) :
    (Matrix.scalar Env t + environment (state x c)).det =
      t ^ 4 + t ^ 3 +
        ((receiverDet x c : ℂ) - (determinantGap : ℂ) * (inputDet x c : ℂ)) * t ^ 2 +
        (jumpProduct : ℂ) * (inputDet x c : ℂ) * t +
        (jumpProduct : ℂ) ^ 2 * (inputDet x c : ℂ) ^ 2 := by
  rw [environment_entries]
  have h := complement_pencil_algebra m (x : ℂ) c (star c) t m_sq
  dsimp only at h
  have hc : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  rw [hc] at h
  simpa [receiverDet, receiverPopulation, inputDet, survival, up, determinantGap, jumpProduct] using h

theorem environment_det (x : ℝ) (c : ℂ) :
    (environment (state x c)).det =
      (jumpProduct : ℂ) ^ 2 * (inputDet x c : ℂ) ^ 2 := by
  simpa using environment_pencil x c 0

/-- At zero input determinant the complement has the receiver's pencil,
with two extra zero roots. -/
theorem pure_pencils (x : ℝ) (c t : ℂ) (h : inputDet x c = 0) :
    (Matrix.scalar Env t + environment (state x c)).det =
      t ^ 2 * (Matrix.scalar Qubit t + receiver (state x c)).det := by
  rw [environment_pencil, receiver_pencil, h]
  push_cast
  ring

/-- The two jump eigenvalues separate from the quadratic no-jump block for
diagonal inputs. This factors the actual complementary determinant. -/
theorem environment_diagonal_pencil (x : ℝ) (t : ℂ) :
    (Matrix.scalar Env t + environment (state x 0)).det =
      (t + (up : ℂ) * (1 - (x : ℂ))) * (t + (down : ℂ) * (x : ℂ)) *
        (t ^ 2 + (1 - (up : ℂ) * (1 - (x : ℂ)) - (down : ℂ) * (x : ℂ)) * t +
          (jumpProduct : ℂ) * (x : ℂ) * (1 - (x : ℂ))) := by
  rw [environment_pencil]
  simp [receiverDet, receiverPopulation, inputDet, survival, up, down, determinantGap, jumpProduct]
  ring

end
end PrivacyChannel

#print axioms PrivacyChannel.kraus_eq_registered
#print axioms PrivacyChannel.kraus_tracePreserving
#print axioms PrivacyChannel.receiver_trace
#print axioms PrivacyChannel.environment_trace
#print axioms PrivacyChannel.state_trace
#print axioms PrivacyChannel.receiver_entries
#print axioms PrivacyChannel.input_det
#print axioms PrivacyChannel.receiver_det
#print axioms PrivacyChannel.receiverDet_expansion
#print axioms PrivacyChannel.determinant_ranges
#print axioms PrivacyChannel.receiver_diagonal
#print axioms PrivacyChannel.receiver_pencil
#print axioms PrivacyChannel.environment_pencil
#print axioms PrivacyChannel.environment_det
#print axioms PrivacyChannel.pure_pencils
#print axioms PrivacyChannel.environment_diagonal_pencil
