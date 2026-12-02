import Mathlib
import PrivacySpectra

/-! A rational enclosure of the fixed diagonal private-information witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators ComplexOrder Matrix

namespace PrivacyWitness

noncomputable section

abbrev damping : ℝ := 49 / 100
abbrev bath : ℝ := 1 / 100

/-- The diagonal input with excited population `x`. -/
def input (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 - x : ℝ) : ℂ), (x : ℂ)]

def bobExcited (x : ℝ) : ℝ := (1 - damping) * x + damping * bath

def bobSpectrum (x : ℝ) : Fin 2 → ℝ := ![1 - bobExcited x, bobExcited x]

def jumpUp (x : ℝ) : ℝ := damping * bath * (1 - x)

def jumpDown (x : ℝ) : ℝ := damping * (1 - bath) * x

def blockGround (x : ℝ) : ℝ := (1 - x) * (1 - damping * bath)

def blockExcited (x : ℝ) : ℝ := x * (1 - damping * (1 - bath))

def blockCrossSquare (x : ℝ) : ℝ := (1 - damping) * x * (1 - x)

def blockDiscriminant (x : ℝ) : ℝ :=
  (blockGround x - blockExcited x) ^ 2 + 4 * blockCrossSquare x

def blockLower (x : ℝ) : ℝ :=
  (blockGround x + blockExcited x - Real.sqrt (blockDiscriminant x)) / 2

def blockUpper (x : ℝ) : ℝ :=
  (blockGround x + blockExcited x + Real.sqrt (blockDiscriminant x)) / 2

def eveSpectrum (x : ℝ) : Fin 4 → ℝ :=
  ![jumpUp x, jumpDown x, blockLower x, blockUpper x]

def bitTerm (x : ℝ) : ℝ := x * (-Real.log x) / Real.log 2

def entropy {n : ℕ} (spectrum : Fin n → ℝ) : ℝ := ∑ i, bitTerm (spectrum i)

def bobEntropy (x : ℝ) : ℝ := entropy (bobSpectrum x)

def eveEntropy (x : ℝ) : ℝ := entropy (eveSpectrum x)

def coherentInformation (x : ℝ) : ℝ := bobEntropy x - eveEntropy x

/-- Equal-weight Holevo expression for a state family affine in its population. -/
def holevo (S : ℝ → ℝ) (x y : ℝ) : ℝ := S ((x + y) / 2) - (S x + S y) / 2

def privateGap (x y : ℝ) : ℝ := holevo bobEntropy x y - holevo eveEntropy x y

theorem holevo_sub_eq_jensen (SB SE : ℝ → ℝ) (x y : ℝ) :
    holevo SB x y - holevo SE x y = holevo (fun z => SB z - SE z) x y := by
  unfold holevo
  ring

theorem privateGap_eq_jensen (x y : ℝ) :
    privateGap x y = holevo coherentInformation x y :=
  holevo_sub_eq_jensen bobEntropy eveEntropy x y

theorem spectra_trace (x : ℝ) : (∑ i, bobSpectrum x i) = 1 ∧ (∑ i, eveSpectrum x i) = 1 := by
  constructor
  · simp [bobSpectrum, Fin.sum_univ_two]
  · norm_num [eveSpectrum, Fin.sum_univ_succ, jumpUp, jumpDown, blockLower, blockUpper,
      blockGround, blockExcited]
    ring

private abbrev ln2Lower : ℚ := 6931471803 / 10000000000
private abbrev ln2Upper : ℚ := 6931471808 / 10000000000
private abbrev logError : ℚ := 1 / (2 ^ 30)

/-- First 30 terms of `-log m`, expanded at `m = 1`. -/
private def logPoly (m : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 30, (1 - m) ^ (i + 1) / ((i + 1 : ℕ) : ℚ)

private theorem cast_logPoly (m : ℚ) :
    ((logPoly m : ℚ) : ℝ) =
      ∑ i ∈ Finset.range 30, (1 - (m : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) := by
  simp [logPoly]

private theorem log_anchor (a lower upper : ℚ) (shift : ℕ)
    (ha : 0 < a) (hm : |1 - a * 2 ^ shift| ≤ 1 / 2)
    (hlo : lower ≤ logPoly (a * 2 ^ shift) + (shift : ℚ) * ln2Lower - logError)
    (hhi : logPoly (a * 2 ^ shift) + (shift : ℚ) * ln2Upper + logError ≤ upper) :
    (lower : ℝ) ≤ -Real.log (a : ℝ) ∧ -Real.log (a : ℝ) ≤ (upper : ℝ) := by
  let m : ℚ := a * 2 ^ shift
  have hmr : |1 - (m : ℝ)| ≤ 1 / 2 := by
    have hm' : |1 - m| ≤ 1 / 2 := hm
    have hr : ((|1 - m| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 hm'
    push_cast at hr
    exact hr
  have hlt : |1 - (m : ℝ)| < 1 := lt_of_le_of_lt hmr (by norm_num)
  have seriesBound := Real.abs_log_sub_add_sum_range_le hlt 30
  rw [sub_sub_cancel, ← cast_logPoly] at seriesBound
  have tail : |1 - (m : ℝ)| ^ 31 / (1 - |1 - (m : ℝ)|) ≤ (logError : ℝ) := by
    calc
      _ ≤ ((1 / 2 : ℝ) ^ 31) / (1 - 1 / 2) := by
        gcongr
      _ = _ := by norm_num
  have ⟨errorLower, errorUpper⟩ := abs_le.mp (seriesBound.trans tail)
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have shift_nonneg : 0 ≤ (shift : ℝ) := Nat.cast_nonneg _
  have scaledLog : Real.log (m : ℝ) = Real.log (a : ℝ) + (shift : ℝ) * Real.log 2 := by
    simp only [m, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    rw [Real.log_mul har.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow]
  have log2lo : (ln2Lower : ℝ) ≤ Real.log 2 := by
    convert Real.log_two_gt_d9.le using 1; norm_num
  have log2hi : Real.log 2 ≤ (ln2Upper : ℝ) := by
    convert Real.log_two_lt_d9.le using 1; norm_num
  have shiftLo := mul_le_mul_of_nonneg_left log2lo shift_nonneg
  have shiftHi := mul_le_mul_of_nonneg_left log2hi shift_nonneg
  have hlo' : (lower : ℝ) ≤ (logPoly m : ℝ) + (shift : ℝ) * (ln2Lower : ℝ) -
      (logError : ℝ) := by
    exact_mod_cast (show lower ≤ logPoly m + (shift : ℚ) * ln2Lower - logError from hlo)
  have hhi' : (logPoly m : ℝ) + (shift : ℝ) * (ln2Upper : ℝ) + (logError : ℝ) ≤
      (upper : ℝ) := by
    exact_mod_cast (show logPoly m + (shift : ℚ) * ln2Upper + logError ≤ upper from hhi)
  rw [scaledLog] at errorLower errorUpper
  constructor <;> linarith only [errorLower, errorUpper, shiftLo, shiftHi, hlo', hhi']

/-- A rational enclosure for a single actual entropy term, including all log errors. -/
private theorem entropy_anchor {x : ℝ} (a b logLow logHigh low high : ℚ) (shift : ℕ)
    (a_pos : 0 < a) (valueLow : (a : ℝ) ≤ x) (valueHigh : x ≤ (b : ℝ))
    (mantissa : |1 - a * 2 ^ shift| ≤ 1 / 2)
    (logLowerCheck : logLow ≤ logPoly (a * 2 ^ shift) + (shift : ℚ) * ln2Lower - logError)
    (logUpperCheck : logPoly (a * 2 ^ shift) + (shift : ℚ) * ln2Upper + logError ≤ logHigh)
    (logNonneg : 0 ≤ logLow - (b - a) / a)
    (lowerCheck : low ≤ a * (logLow - (b - a) / a) / ln2Upper)
    (upperCheck : b * logHigh / ln2Lower ≤ high) :
    (low : ℝ) ≤ bitTerm x ∧ bitTerm x ≤ (high : ℝ) := by
  obtain ⟨anchorLow, anchorHigh⟩ := log_anchor a logLow logHigh shift a_pos mantissa
    logLowerCheck logUpperCheck
  have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast a_pos
  have hx : 0 < x := ha.trans_le valueLow
  have hratio : 0 < x / (a : ℝ) := div_pos hx ha
  have shiftedLog : Real.log x - Real.log (a : ℝ) ≤ ((b : ℝ) - a) / a := by
    rw [← Real.log_div hx.ne' ha.ne']
    calc
      _ ≤ x / (a : ℝ) - 1 := Real.log_le_sub_one_of_pos hratio
      _ ≤ (b : ℝ) / a - 1 := by gcongr
      _ = _ := by rw [sub_div, div_self ha.ne']
  have surpriseLow : (logLow : ℝ) - ((b : ℝ) - a) / a ≤ -Real.log x := by linarith
  have surpriseHigh : -Real.log x ≤ (logHigh : ℝ) := by
    have ht := (Real.log_le_log_iff ha hx).2 valueLow
    linarith
  have hp : 0 ≤ (logLow : ℝ) - ((b : ℝ) - a) / a := by exact_mod_cast logNonneg
  have log2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log2LowerPos : (0 : ℝ) < (ln2Lower : ℝ) := by norm_num
  have log2lo : (ln2Lower : ℝ) ≤ Real.log 2 := by
    convert Real.log_two_gt_d9.le using 1; norm_num
  have log2hi : Real.log 2 ≤ (ln2Upper : ℝ) := by
    convert Real.log_two_lt_d9.le using 1; norm_num
  have slNonneg := hp.trans surpriseLow
  have shNonneg := slNonneg.trans surpriseHigh
  have bNonneg := hx.le.trans valueHigh
  have leftNonneg := mul_nonneg hx.le slNonneg
  have rightNonneg := mul_nonneg bNonneg shNonneg
  have lo : (low : ℝ) ≤ (a : ℝ) * ((logLow : ℝ) - ((b : ℝ) - a) / a) /
      (ln2Upper : ℝ) := by exact_mod_cast lowerCheck
  have hi : (b : ℝ) * (logHigh : ℝ) / (ln2Lower : ℝ) ≤ (high : ℝ) := by
    exact_mod_cast upperCheck
  constructor
  · apply lo.trans
    unfold bitTerm
    gcongr
  · apply _root_.le_trans _ hi
    unfold bitTerm
    gcongr

private theorem sqrt_bracket {d lo hi : ℝ} (lo_pos : 0 ≤ lo) (hi_pos : 0 ≤ hi)
    (under : lo ^ 2 ≤ d) (above : d ≤ hi ^ 2) : lo ≤ Real.sqrt d ∧ Real.sqrt d ≤ hi := by
  constructor
  · rw [← Real.sqrt_sq lo_pos]
    exact Real.sqrt_le_sqrt under
  · rw [← Real.sqrt_sq hi_pos]
    exact Real.sqrt_le_sqrt above

/-- All entries are rational. Each supplied endpoint is checked by the kernel. -/
private structure Certificate where
  eigenLow : ℚ
  eigenHigh : ℚ
  shift : ℕ
  logLow : ℚ
  logHigh : ℚ
  entropyLow : ℚ
  entropyHigh : ℚ

private def Certified (c : Certificate) : Prop :=
  0 < c.eigenLow ∧
  |1 - c.eigenLow * 2 ^ c.shift| ≤ 1 / 2 ∧
  c.logLow ≤ logPoly (c.eigenLow * 2 ^ c.shift) + c.shift * ln2Lower - logError ∧
  logPoly (c.eigenLow * 2 ^ c.shift) + c.shift * ln2Upper + logError ≤ c.logHigh ∧
  0 ≤ c.logLow - (c.eigenHigh - c.eigenLow) / c.eigenLow ∧
  c.entropyLow ≤ c.eigenLow * (c.logLow - (c.eigenHigh - c.eigenLow) / c.eigenLow) / ln2Upper ∧
  c.eigenHigh * c.logHigh / ln2Lower ≤ c.entropyHigh

private def EigenBound (c : Certificate) (x : ℝ) : Prop :=
  (c.eigenLow : ℝ) ≤ x ∧ x ≤ (c.eigenHigh : ℝ)

private theorem certifiedTerm (c : Certificate) (hc : Certified c) {x : ℝ} (hx : EigenBound c x) :
    (c.entropyLow : ℝ) ≤ bitTerm x ∧ bitTerm x ≤ (c.entropyHigh : ℝ) :=
  entropy_anchor _ _ _ _ _ _ c.shift hc.1 hx.1 hx.2 hc.2.1 hc.2.2.1 hc.2.2.2.1
    hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2

private theorem sumCertificates {n : ℕ} (eigenvalues : Fin n → ℝ) (c : Fin n → Certificate)
    (pass : ∀ i, Certified (c i)) (bound : ∀ i, EigenBound (c i) (eigenvalues i)) :
    (∑ i, ((c i).entropyLow : ℝ)) ≤ entropy eigenvalues ∧
      entropy eigenvalues ≤ ∑ i, ((c i).entropyHigh : ℝ) :=
  ⟨Finset.sum_le_sum (fun i _ => (certifiedTerm (c i) (pass i) (bound i)).1),
    Finset.sum_le_sum (fun i _ => (certifiedTerm (c i) (pass i) (bound i)).2)⟩

-- Entries: eigenvalue lower and upper, dyadic shift, negative-log lower and upper,
-- and bit-entropy lower and upper. All rows use actual population functions below.

private theorem sqrt09 : ((95147287927717 / 100000000000000) : ℝ) ≤ Real.sqrt (blockDiscriminant (9 / 100)) ∧
    Real.sqrt (blockDiscriminant (9 / 100)) ≤ ((47573643963859 / 50000000000000) : ℝ) := by
  apply sqrt_bracket <;> norm_num [blockDiscriminant, blockGround, blockExcited, blockCrossSquare]

private def bobData09 : Fin 2 → Certificate :=
  ![⟨(2373 / 2500), (2373 / 2500), 0, (52135753 / 1000000000), (13033939 / 250000000), (71395019 / 1000000000), (2855801 / 40000000)⟩,
    ⟨(127 / 2500), (127 / 2500), 4, (1489929461 / 500000000), (2979858927 / 1000000000), (109195303 / 500000000), (13649413 / 62500000)⟩]

private theorem bobCertificates09 (i : Fin 2) : Certified (bobData09 i) := by
  fin_cases i <;> norm_num [Certified, bobData09, logPoly, Finset.sum_range_succ]

private theorem bobEigenvalues09 (i : Fin 2) :
    EigenBound (bobData09 i) (bobSpectrum (9 / 100) i) := by
  fin_cases i <;> norm_num [EigenBound, bobData09, bobSpectrum, bobExcited]

theorem bobEntropy09 : ((463657 / 1600000) : ℝ) ≤ bobEntropy (9 / 100) ∧
    bobEntropy (9 / 100) ≤ ((289785633 / 1000000000) : ℝ) := by
  have enclosure := sumCertificates (bobSpectrum (9 / 100)) bobData09
    bobCertificates09 bobEigenvalues09
  norm_num [Fin.sum_univ_succ, bobData09] at enclosure
  exact enclosure

private def eveData09 : Fin 4 → Certificate :=
  ![⟨(4459 / 1000000), (4459 / 1000000), 8, (21651323 / 4000000), (5412830757 / 1000000000), (4352577 / 125000000), (34820617 / 1000000000)⟩,
    ⟨(43659 / 1000000), (43659 / 1000000), 5, (313134583 / 100000000), (626269167 / 200000000), (98616449 / 500000000), (1972329 / 10000000)⟩,
    ⟨(20456036141 / 100000000000000), (40912072283 / 200000000000000), 12, (265457733 / 31250000), (1698929493 / 200000000), (100277 / 40000000), (1253463 / 500000000)⟩,
    ⟨(190335487927717 / 200000000000000), (95167743963859 / 100000000000000), 0, (12382281 / 250000000), (49529127 / 1000000000), (4250157 / 62500000), (68002517 / 1000000000)⟩]

private theorem eveCertificates09 (i : Fin 4) : Certified (eveData09 i) := by
  fin_cases i <;> norm_num [Certified, eveData09, logPoly, Finset.sum_range_succ]

private theorem eveEigenvalues09 (i : Fin 4) :
    EigenBound (eveData09 i) (eveSpectrum (9 / 100) i) := by
  obtain ⟨rootLower, rootUpper⟩ := sqrt09
  fin_cases i <;> norm_num [EigenBound, eveData09, eveSpectrum, jumpUp, jumpDown,
    blockLower, blockUpper, blockGround, blockExcited]
  all_goals constructor <;> linarith only [rootLower, rootUpper]

theorem eveEntropy09 : ((302562951 / 1000000000) : ℝ) ≤ eveEntropy (9 / 100) ∧
    eveEntropy (9 / 100) ≤ ((3782037 / 12500000) : ℝ) := by
  have enclosure := sumCertificates (eveSpectrum (9 / 100)) eveData09
    eveCertificates09 eveEigenvalues09
  norm_num [Fin.sum_univ_succ, eveData09] at enclosure
  exact enclosure

private theorem sqrt50 : ((75342418994879 / 100000000000000) : ℝ) ≤ Real.sqrt (blockDiscriminant (1 / 2)) ∧
    Real.sqrt (blockDiscriminant (1 / 2)) ≤ ((235445059359 / 312500000000) : ℝ) := by
  apply sqrt_bracket <;> norm_num [blockDiscriminant, blockGround, blockExcited, blockCrossSquare]

private def bobData50 : Fin 2 → Certificate :=
  ![⟨(7401 / 10000), (7401 / 10000), 1, (60193993 / 200000000), (18810623 / 62500000), (5021207 / 15625000), (321357253 / 1000000000)⟩,
    ⟨(2599 / 10000), (2599 / 10000), 2, (269491667 / 200000000), (1347458339 / 1000000000), (505238181 / 1000000000), (63154773 / 125000000)⟩]

private theorem bobCertificates50 (i : Fin 2) : Certified (bobData50 i) := by
  fin_cases i <;> norm_num [Certified, bobData50, logPoly, Finset.sum_range_succ]

private theorem bobEigenvalues50 (i : Fin 2) :
    EigenBound (bobData50 i) (bobSpectrum (1 / 2) i) := by
  fin_cases i <;> norm_num [EigenBound, bobData50, bobSpectrum, bobExcited]

theorem bobEntropy50 : ((826595429 / 1000000000) : ℝ) ≤ bobEntropy (1 / 2) ∧
    bobEntropy (1 / 2) ≤ ((826595437 / 1000000000) : ℝ) := by
  have enclosure := sumCertificates (bobSpectrum (1 / 2)) bobData50
    bobCertificates50 bobEigenvalues50
  norm_num [Fin.sum_univ_succ, bobData50] at enclosure
  exact enclosure

private def eveData50 : Fin 4 → Certificate :=
  ![⟨(49 / 20000), (49 / 20000), 9, (6011667251 / 1000000000), (3005833629 / 500000000), (2656107 / 125000000), (21248857 / 1000000000)⟩,
    ⟨(4851 / 20000), (4851 / 20000), 2, (708273701 / 500000000), (708273703 / 500000000), (99137263 / 200000000), (247843159 / 500000000)⟩,
    ⟨(492440641 / 625000000000), (157581005121 / 200000000000000), 10, (7146132997 / 1000000000), (1429226601 / 200000000), (8123057 / 1000000000), (4061529 / 500000000)⟩,
    ⟨(150842418994879 / 200000000000000), (471382559359 / 625000000000), 0, (35260207 / 125000000), (282081659 / 1000000000), (306932499 / 1000000000), (306932503 / 1000000000)⟩]

private theorem eveCertificates50 (i : Fin 4) : Certified (eveData50 i) := by
  fin_cases i <;> norm_num [Certified, eveData50, logPoly, Finset.sum_range_succ]

private theorem eveEigenvalues50 (i : Fin 4) :
    EigenBound (eveData50 i) (eveSpectrum (1 / 2) i) := by
  obtain ⟨rootLower, rootUpper⟩ := sqrt50
  fin_cases i <;> norm_num [EigenBound, eveData50, eveSpectrum, jumpUp, jumpDown,
    blockLower, blockUpper, blockGround, blockExcited]
  all_goals constructor <;> linarith only [rootLower, rootUpper]

theorem eveEntropy50 : ((831990727 / 1000000000) : ℝ) ≤ eveEntropy (1 / 2) ∧
    eveEntropy (1 / 2) ≤ ((51999421 / 62500000) : ℝ) := by
  have enclosure := sumCertificates (eveSpectrum (1 / 2)) eveData50
    eveCertificates50 eveEigenvalues50
  norm_num [Fin.sum_univ_succ, eveData50] at enclosure
  exact enclosure

private theorem sqrt91 : ((55741994940977 / 100000000000000) : ℝ) ≤ Real.sqrt (blockDiscriminant (91 / 100)) ∧
    Real.sqrt (blockDiscriminant (91 / 100)) ≤ ((27870997470489 / 50000000000000) : ℝ) := by
  apply sqrt_bracket <;> norm_num [blockDiscriminant, blockGround, blockExcited, blockCrossSquare]

private def bobData91 : Fin 2 → Certificate :=
  ![⟨(531 / 1000), (531 / 1000), 1, (79124157 / 125000000), (632993259 / 1000000000), (242458909 / 500000000), (242458911 / 500000000)⟩,
    ⟨(469 / 1000), (469 / 1000), 1, (757152509 / 1000000000), (2957627 / 3906250), (512307539 / 1000000000), (256153771 / 500000000)⟩]

private theorem bobCertificates91 (i : Fin 2) : Certified (bobData91 i) := by
  fin_cases i <;> norm_num [Certified, bobData91, logPoly, Finset.sum_range_succ]

private theorem bobEigenvalues91 (i : Fin 2) :
    EigenBound (bobData91 i) (bobSpectrum (91 / 100) i) := by
  fin_cases i <;> norm_num [EigenBound, bobData91, bobSpectrum, bobExcited]

theorem bobEntropy91 : ((997225357 / 1000000000) : ℝ) ≤ bobEntropy (91 / 100) ∧
    bobEntropy (91 / 100) ≤ ((249306341 / 250000000) : ℝ) := by
  have enclosure := sumCertificates (bobSpectrum (91 / 100)) bobData91
    bobCertificates91 bobEigenvalues91
  norm_num [Fin.sum_univ_succ, bobData91] at enclosure
  exact enclosure

private def eveData91 : Fin 4 → Certificate :=
  ![⟨(441 / 1000000), (441 / 1000000), 11, (3863232839 / 500000000), (7726465687 / 1000000000), (4915797 / 1000000000), (2457899 / 500000000)⟩,
    ⟨(441441 / 1000000), (441441 / 1000000), 1, (408855451 / 500000000), (163542181 / 200000000), (260385621 / 500000000), (104154249 / 200000000)⟩,
    ⟨(34902529511 / 100000000000000), (69805059023 / 200000000000000), 12, (1592073231 / 200000000), (1990091541 / 250000000), (4008339 / 1000000000), (200417 / 50000000)⟩,
    ⟨(111553794940977 / 200000000000000), (55776897470489 / 100000000000000), 1, (72976303 / 125000000), (145952607 / 250000000), (469786721 / 1000000000), (234893363 / 500000000)⟩]

private theorem eveCertificates91 (i : Fin 4) : Certified (eveData91 i) := by
  fin_cases i <;> norm_num [Certified, eveData91, logPoly, Finset.sum_range_succ]

private theorem eveEigenvalues91 (i : Fin 4) :
    EigenBound (eveData91 i) (eveSpectrum (91 / 100) i) := by
  obtain ⟨rootLower, rootUpper⟩ := sqrt91
  fin_cases i <;> norm_num [EigenBound, eveData91, eveSpectrum, jumpUp, jumpDown,
    blockLower, blockUpper, blockGround, blockExcited]
  all_goals constructor <;> linarith only [rootLower, rootUpper]

theorem eveEntropy91 : ((999482099 / 1000000000) : ℝ) ≤ eveEntropy (91 / 100) ∧
    eveEntropy (91 / 100) ≤ ((999482109 / 1000000000) : ℝ) := by
  have enclosure := sumCertificates (eveSpectrum (91 / 100)) eveData91
    eveCertificates91 eveEigenvalues91
  norm_num [Fin.sum_univ_succ, eveData91] at enclosure
  exact enclosure

/-- The registered mixed-letter gap exceeds the conservative certified lower bound. -/
theorem privateGap_gt_00212 : (212 / 100000 : ℝ) < privateGap (9 / 100) (91 / 100) := by
  norm_num [privateGap, holevo]
  linarith only [bobEntropy50.1, bobEntropy09.2, bobEntropy91.2,
    eveEntropy50.2, eveEntropy09.1, eveEntropy91.1]


section PhysicalBridge

open Polynomial

/-- The diagonal population family is the actual input family of the Kraus module. -/
theorem input_eq_channel_state (x : ℝ) : input x = PrivacyChannel.state x 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [input, PrivacyChannel.state]

theorem diagonal_state_valid {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (PrivacyChannel.state x 0).PosSemidef ∧ (PrivacyChannel.state x 0).trace = 1 := by
  refine ⟨?_, PrivacyChannel.state_trace x 0⟩
  rw [← input_eq_channel_state, input, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · change 0 ≤ ((1 - x : ℝ) : ℂ)
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hx₁, by simp⟩
  · change 0 ≤ (x : ℂ)
    exact Complex.nonneg_iff.mpr ⟨hx₀, by simp⟩

private theorem state_mean (x y : ℝ) :
    PrivacyChannel.state ((x + y) / 2) 0 =
      (1 / 2 : ℂ) • (PrivacyChannel.state x 0 + PrivacyChannel.state y 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PrivacyChannel.state, smul_eq_mul] <;> ring

/-- The physical average receiver density is the output of the average input. -/
theorem receiver_mean (x y : ℝ) :
    PrivacyChannel.receiver (PrivacyChannel.state ((x + y) / 2) 0) =
      (1 / 2 : ℂ) • (PrivacyChannel.receiver (PrivacyChannel.state x 0) +
        PrivacyChannel.receiver (PrivacyChannel.state y 0)) := by
  rw [state_mean]
  simp only [PrivacyChannel.receiver, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul]
  rw [← Finset.smul_sum, Finset.sum_add_distrib]

/-- The physical average Eve density is computed in the same fixed Kraus basis. -/
theorem environment_mean (x y : ℝ) :
    PrivacyChannel.environment (PrivacyChannel.state ((x + y) / 2) 0) =
      (1 / 2 : ℂ) • (PrivacyChannel.environment (PrivacyChannel.state x 0) +
        PrivacyChannel.environment (PrivacyChannel.state y 0)) := by
  rw [state_mean]
  ext i j
  simp [PrivacyChannel.environment, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, mul_add]

/-- Characteristic factors of the actual receiver matrix for every diagonal input. -/
theorem receiver_charpoly_population (x : ℝ) :
    (PrivacyChannel.receiver (PrivacyChannel.state x 0)).charpoly =
      ∏ i : Fin 2, (X - C (bobSpectrum x i : ℂ)) := by
  have population : PrivacyChannel.receiverPopulation x = bobExcited x := by
    unfold PrivacyChannel.receiverPopulation PrivacyChannel.survival PrivacyChannel.up bobExcited
    ring
  rw [PrivacyChannel.receiver_diagonal, population, Matrix.charpoly_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  fin_cases i <;> simp [bobSpectrum]

private theorem roots_sum (x : ℝ) :
    blockLower x + blockUpper x = 1 - jumpUp x - jumpDown x := by
  unfold blockLower blockUpper blockGround blockExcited jumpUp jumpDown
  ring

private theorem roots_product {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    blockLower x * blockUpper x = PrivacyChannel.jumpProduct * x * (1 - x) := by
  have hcross : 0 ≤ blockCrossSquare x :=
    mul_nonneg (mul_nonneg (by norm_num) hx₀) (sub_nonneg.mpr hx₁)
  have hdisc : 0 ≤ blockDiscriminant x :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hcross)
  unfold blockLower blockUpper
  calc
    _ = ((blockGround x + blockExcited x) ^ 2 - (Real.sqrt (blockDiscriminant x)) ^ 2) / 4 := by
      ring
    _ = _ := by
      rw [Real.sq_sqrt hdisc]
      unfold blockDiscriminant blockGround blockExcited blockCrossSquare PrivacyChannel.jumpProduct
      ring

/-- Characteristic factors of the actual fixed-basis environment, including multiplicities. -/
theorem environment_charpoly_population {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (PrivacyChannel.environment (PrivacyChannel.state x 0)).charpoly =
      ∏ i : Fin 4, (X - C (eveSpectrum x i : ℂ)) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  let M := PrivacyChannel.environment (PrivacyChannel.state x 0)
  have scalarNeg : Matrix.scalar (Fin 4) t - M = -(Matrix.scalar (Fin 4) (-t) + M) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, sub_eq_add_neg, add_comm]
  change (Matrix.scalar (Fin 4) t - M).det = _
  rw [scalarNeg, Matrix.det_neg]
  dsimp only [M]
  rw [PrivacyChannel.environment_diagonal_pencil, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  norm_num [Fin.prod_univ_succ, eveSpectrum]
  have jump0 : (jumpUp x : ℂ) = (PrivacyChannel.up : ℂ) * (1 - (x : ℂ)) := by
    unfold jumpUp PrivacyChannel.up
    push_cast
    ring
  have jump1 : (jumpDown x : ℂ) = (PrivacyChannel.down : ℂ) * (x : ℂ) := by
    unfold jumpDown PrivacyChannel.down
    push_cast
    ring
  rw [← jump0, ← jump1]
  have sumRoots : (blockLower x : ℂ) + (blockUpper x : ℂ) =
      1 - (jumpUp x : ℂ) - (jumpDown x : ℂ) := by exact_mod_cast roots_sum x
  have prodRoots : (blockLower x : ℂ) * (blockUpper x : ℂ) =
      (PrivacyChannel.jumpProduct : ℂ) * (x : ℂ) * (1 - (x : ℂ)) := by
    exact_mod_cast roots_product hx₀ hx₁
  have factor : (t - (blockLower x : ℂ)) * (t - (blockUpper x : ℂ)) =
      t ^ 2 - (1 - (jumpUp x : ℂ) - (jumpDown x : ℂ)) * t +
        (PrivacyChannel.jumpProduct : ℂ) * (x : ℂ) * (1 - (x : ℂ)) := by
    calc
      _ = t ^ 2 - ((blockLower x : ℂ) + (blockUpper x : ℂ)) * t +
          (blockLower x : ℂ) * (blockUpper x : ℂ) := by ring
      _ = _ := by rw [sumRoots, prodRoots]
  calc
    _ = (t - (jumpUp x : ℂ)) * (t - (jumpDown x : ℂ)) *
        (t ^ 2 - (1 - (jumpUp x : ℂ) - (jumpDown x : ℂ)) * t +
          (PrivacyChannel.jumpProduct : ℂ) * (x : ℂ) * (1 - (x : ℂ))) := by ring
    _ = _ := by rw [← factor]; ring

private theorem entropy_from_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin n → ℝ) (h : M.charpoly = ∏ i, (X - C (e i : ℂ))) :
    PrivacySpectra.spectralEntropy M / Real.log 2 = entropy e := by
  have hf : M.charpoly =
      (((Finset.univ : Finset (Fin n)).val.map e).map (fun x : ℝ => X - C (x : ℂ))).prod := by
    rw [h, Multiset.map_map]
    rfl
  rw [PrivacySpectra.spectralEntropy_eq_of_charpoly_factorization M
    ((Finset.univ : Finset (Fin n)).val.map e) hf]
  unfold entropy bitTerm
  rw [← Finset.sum_div, Multiset.map_map]
  congr 1
  change -(∑ i, e i * Real.log (e i)) = ∑ i, e i * (-Real.log (e i))
  simp [mul_neg, Finset.sum_neg_distrib]

def receiverEntropyBits (x : ℝ) : ℝ :=
  PrivacySpectra.spectralEntropy (PrivacyChannel.receiver (PrivacyChannel.state x 0)) / Real.log 2

def environmentEntropyBits (x : ℝ) : ℝ :=
  PrivacySpectra.spectralEntropy (PrivacyChannel.environment (PrivacyChannel.state x 0)) / Real.log 2

theorem receiverEntropyBits_eq (x : ℝ) : receiverEntropyBits x = bobEntropy x :=
  entropy_from_charpoly _ _ (receiver_charpoly_population x)

theorem environmentEntropyBits_eq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    environmentEntropyBits x = eveEntropy x :=
  entropy_from_charpoly _ _ (environment_charpoly_population hx₀ hx₁)

/-- Holevo difference for the two equally weighted diagonal letters, in bits. -/
def physicalPrivateGap (x y : ℝ) : ℝ :=
  holevo receiverEntropyBits x y - holevo environmentEntropyBits x y

theorem physicalPrivateGap_eq_jensen (x y : ℝ) : physicalPrivateGap x y =
    holevo (fun z => receiverEntropyBits z - environmentEntropyBits z) x y :=
  holevo_sub_eq_jensen receiverEntropyBits environmentEntropyBits x y

/-- The closed-form witness is the physical Holevo difference on the diagonal diameter. -/
theorem physicalPrivateGap_eq {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) : physicalPrivateGap x y = privateGap x y := by
  have hm₀ : 0 ≤ (x + y) / 2 := by linarith
  have hm₁ : (x + y) / 2 ≤ 1 := by linarith
  unfold physicalPrivateGap privateGap holevo
  simp only [receiverEntropyBits_eq, environmentEntropyBits_eq hm₀ hm₁,
    environmentEntropyBits_eq hx₀ hx₁, environmentEntropyBits_eq hy₀ hy₁]

/-- Certified positive physical witness at the registered thermal channel. -/
theorem physicalPrivateGap_gt_00212 :
    (212 / 100000 : ℝ) < physicalPrivateGap (9 / 100) (91 / 100) := by
  rw [physicalPrivateGap_eq (x := 9 / 100) (y := 91 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact privateGap_gt_00212

end PhysicalBridge

#print axioms holevo_sub_eq_jensen
#print axioms privateGap_eq_jensen
#print axioms spectra_trace
#print axioms bobEntropy09
#print axioms bobEntropy50
#print axioms bobEntropy91
#print axioms eveEntropy09
#print axioms eveEntropy50
#print axioms eveEntropy91
#print axioms privateGap_gt_00212
#print axioms input_eq_channel_state
#print axioms diagonal_state_valid
#print axioms receiver_mean
#print axioms environment_mean
#print axioms receiver_charpoly_population
#print axioms environment_charpoly_population
#print axioms receiverEntropyBits_eq
#print axioms environmentEntropyBits_eq
#print axioms physicalPrivateGap_eq_jensen
#print axioms physicalPrivateGap_eq
#print axioms physicalPrivateGap_gt_00212

end
end PrivacyWitness
