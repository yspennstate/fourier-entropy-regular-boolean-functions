import FEILemmas_Verified
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact finite statements used in the paper, and the two examples of the remark on balance.
The infinite normalizer enclosure and analytic regular-function theorem are
reported in the accompanying section, not asserted as Lean theorems here.
All finite computations use kernel reduction or proof-producing tactics.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

open scoped BigOperators
namespace FEICertified

/-- Central-binomial probability; its index is half the even dimension. -/
def c (m : ℕ) : ℚ := (Nat.centralBinom m : ℚ) / 4 ^ m

/-- The finite telescoped harmonic bound in Theorem 1.2. -/
def S (m : ℕ) : ℚ := 1 + ∑ k ∈ Finset.range m,
  (1 - c (k+1)) / (2 * (k+1 : ℚ) * (2 * (k+1 : ℚ) - 1))

theorem c_step (m : ℕ) :
    (2 * (m : ℚ) + 2) * c (m+1) = (2 * (m : ℚ) + 1) * c m := by
  have hb : ((m : ℚ) + 1) * (Nat.centralBinom (m+1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold c
  rw [pow_succ]
  field_simp
  nlinarith [hb]

theorem c_atom_difference (m : ℕ) :
    c (m+1) - c m = -c (m+1) / (2 * (m : ℚ) + 1) := by
  have hb := c_step m
  have hn : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  apply (eq_div_iff hn).2
  nlinarith

/-- The three harmonic-difference terms before the atom correction. -/
theorem harmonic_three_terms (m a : ℚ) (hm : 0 < m) (hodd : 2*m-1 ≠ 0) :
    (1/(2*m-1) + 1/(2*m)) - (1-a)/(2*m) - 1/(2*m) =
      1/(2*m*(2*m-1)) + a/(2*m) := by
  have h : 2*m ≠ 0 := by positivity
  field_simp
  ring

/-- Adding c_m-c_(m-1) gives the exact telescoping increment. -/
theorem harmonic_atom_cancellation (m a : ℚ) (hm : 0 < m) (hodd : 2*m-1 ≠ 0) :
    1/(2*m*(2*m-1)) + a/(2*m) - a/(2*m-1) =
      (1-a)/(2*m*(2*m-1)) := by
  have h : 2*m ≠ 0 := by positivity
  field_simp
  ring

theorem S_step (m : ℕ) :
    S (m+1) - S m =
      (1-c (m+1))/(2*(m+1 : ℚ)*(2*(m+1 : ℚ)-1)) := by
  simp only [S, Finset.sum_range_succ]
  ring

theorem S_difference (m : ℕ) (hm : 1 ≤ m) :
    S m - S (m-1) = (1-c m)/(2*(m : ℚ)*(2*(m : ℚ)-1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using S_step k

theorem c_lt_one (m : ℕ) (hm : 1 ≤ m) : c m < 1 := by
  unfold c
  apply (div_lt_one (by positivity : (0 : ℚ) < 4^m)).2
  exact_mod_cast Nat.centralBinom_lt_four_pow (by omega : m ≠ 0)

theorem S_strict_step (m : ℕ) : S m < S (m+1) := by
  have h := S_step m
  have hc := c_lt_one (m+1) (by omega)
  have ho : (0 : ℚ) < 2*(m+1 : ℚ)-1 := by
    have hn : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd : (0 : ℚ) < 2*(m+1 : ℚ)*(2*(m+1 : ℚ)-1) := mul_pos (by positivity) ho
  have hp := div_pos (sub_pos.mpr hc) hd
  linarith

/-- The harmonic increment and the exact binomial atom imply the S increment. -/
theorem harmonic_increment_add_atom (m : ℕ) (A B : ℚ)
    (hH : A-B = 1/(2*(m+1 : ℚ)-1) + 1/(2*(m+1 : ℚ)) -
      (1-c (m+1))/(2*(m+1 : ℚ)) - 1/(2*(m+1 : ℚ))) :
    (A+c (m+1))-(B+c m) = S (m+1)-S m := by
  have hm : (0 : ℚ) < m+1 := by positivity
  have ho : (2*(m+1 : ℚ)-1) ≠ 0 := by
    have hn : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith
  have hh := harmonic_three_terms (m+1) (c (m+1)) hm ho
  have ha := c_atom_difference m
  have hc := harmonic_atom_cancellation (m+1) (c (m+1)) hm ho
  rw [S_step]
  have hden : 2*(m+1 : ℚ)-1 = 2*(m : ℚ)+1 := by ring
  rw [hden] at hh hc hH ⊢
  linear_combination hH + hh + ha + hc

/-- Original recurrence lemma instantiated by actual central binomial coefficients. -/
theorem central_binomial_odd_correction (m : ℕ) (hm : 1 ≤ m) :
    4^m ≤ 2*m*Nat.centralBinom m := by
  exact FEI.two_m_central_binom_ge_pow4 Nat.centralBinom (by decide)
    Nat.succ_mul_centralBinom_succ m hm

theorem S_small_values : S 0 = 1 ∧ S 1 = 5/4 ∧ S 2 = 125/96 := by
  norm_num [S, c, Nat.centralBinom, Finset.sum_range_succ, Nat.choose]

theorem mehler_dirichlet_polynomial_identity (x : ℚ) :
    (1+x/2+10/9*x^2)^2*(1-x)-1 =
      x^2*(3/4-x)*(53/27+65/81*x+100/81*x^2) := by ring

theorem mehler_dirichlet_polynomial_nonneg (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3/4) :
    0 ≤ (1+x/2+10/9*x^2)^2*(1-x)-1 := by
  have hid : (1+x/2+10/9*x^2)^2*(1-x)-1 =
      x^2*(3/4-x)*(53/27+65/81*x+100/81*x^2) := by ring
  rw [hid]
  apply mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx'))
  positivity

/-- Natural-number gate counts are essential in the quadratic normalizer. -/
theorem integer_gate_normalizer (m : ℕ) (hm : 2 ≤ m) :
    4 * (4 * m * m - 1 + 6 * m) ≤ 27 * m * m := FEI.centered_multi_bound m hm

/-- Spins are +1 for a zero bit and -1 for a one bit. -/
def spin (x i : ℕ) : ℤ := if x.testBit i then -1 else 1

def weightedScore (x : ℕ) : ℤ :=
  5 * spin x 0 + ((List.range 6).map (fun i => spin x (i+1))).sum

/-- The actual seven-bit LTF sgn(5x₁+x₂+⋯+x₇). -/
def nearDictator (x : ℕ) : ℤ := if 0 < weightedScore x then 1 else -1

def bitWeight (s : ℕ) : ℕ := (List.range 7).countP s.testBit

/-- Integer Walsh character for a subset encoded by its seven-bit mask. -/
def walsh (s x : ℕ) : ℤ := if (bitWeight (s &&& x)) % 2 = 0 then 1 else -1

def walshNumerator (s : ℕ) : ℤ :=
  ((List.range 128).map (fun x => nearDictator x * walsh s x)).sum

def coefficient (s : ℕ) : ℚ := (walshNumerator s : ℚ) / 128

def influence (i : ℕ) : ℚ :=
  ((List.range 128).countP (fun x => decide (nearDictator x ≠ nearDictator (x ^^^ 2^i))) : ℚ) / 128

def centeredInfluence : ℚ := ∑ i ∈ Finset.range 7, min (influence i) (1-influence i)

/-- The LTF differs from its first coordinate at exactly two antipodal inputs. -/
def fastNearDictator (x : ℕ) : ℤ :=
  if x = 1 then 1 else if x = 126 then -1 else spin x 0

theorem nearDictator_eq_fast : ∀ x : Fin 128, nearDictator x = fastNearDictator x := by
  intro x
  fin_cases x <;> decide +kernel

/-- Reuse the checked truth table, so each Walsh sum reduces only simple entries. -/
theorem walshNumerator_eq_fast (s : ℕ) : walshNumerator s =
    ((List.range 128).map (fun x => fastNearDictator x * walsh s x)).sum := by
  unfold walshNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [nearDictator_eq_fast ⟨x, List.mem_range.mp hx⟩]

/-- Complete exact Walsh table: 0 at even sets, signed four at the small odd sets. -/
theorem nearDictator_walsh_table : ∀ s : Fin 128,
    walshNumerator s = if s.val = 1 then 124 else
      if bitWeight s.val % 2 = 0 then 0 else if s.val.testBit 0 then -4 else 4 := by
  intro s
  rw [walshNumerator_eq_fast]
  fin_cases s <;> decide +kernel

theorem nearDictator_no_ties : ∀ x : Fin 128, weightedScore x ≠ 0 := by decide +kernel

theorem nearDictator_balanced : walshNumerator 0 = 0 := by
  exact nearDictator_walsh_table ⟨0, by decide⟩

theorem nearDictator_influences : ∀ i : Fin 7,
    influence i = if i.val = 0 then 31/32 else 1/32 := by decide +kernel

theorem nearDictator_essential : ∀ i : Fin 7, 0 < influence i := by
  intro i
  rw [nearDictator_influences i]
  split_ifs <;> norm_num

theorem nearDictator_D : centeredInfluence = 7/32 := by decide +kernel

theorem odd_subset_count : ((Finset.range 128).filter
    (fun s => s ≠ 1 ∧ bitWeight s % 2 = 1)).card = 63 := by decide +kernel

theorem nearDictator_squared_coefficient (s : Fin 128) :
    coefficient s ^ 2 = if s.val = 1 then 961/1024 else
      if bitWeight s.val % 2 = 0 then 0 else 1/1024 := by
  unfold coefficient
  rw [nearDictator_walsh_table s]
  split_ifs <;> norm_num

theorem witness_parseval_arithmetic : (961 : ℚ)/1024 + 63/1024 = 1 := by norm_num

noncomputable def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2
noncomputable def entropyAtom (p : ℝ) : ℝ := -p * logTwo p
noncomputable def spectralEntropy : ℝ :=
  ∑ s ∈ Finset.range 128, entropyAtom ((coefficient s : ℝ)^2)


theorem logTwo_one_over_1024 : logTwo (1/1024) = -10 := by
  unfold logTwo
  rw [show (1/1024 : ℝ) = ((2 : ℝ)^10)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  apply (div_eq_iff (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).2
  ring

attribute [irreducible] coefficient walshNumerator nearDictator

set_option maxHeartbeats 100000 in
/-- Exact entropy expression from the actual Fourier transform. -/
theorem nearDictator_entropy : spectralEntropy =
    -(961/1024 : ℝ)*logTwo (961/1024) + (63/1024 : ℝ)*10 := by
  classical

  have ht (s : ℕ) (hs : s ∈ Finset.range 128) :
      entropyAtom ((coefficient s : ℝ)^2) =
      (if s = 1 then entropyAtom (961/1024) else 0) +
      (if s ≠ 1 ∧ bitWeight s % 2 = 1 then entropyAtom (1/1024) else 0) := by

    have hb := nearDictator_squared_coefficient ⟨s, Finset.mem_range.mp hs⟩
    change coefficient s ^ 2 = _ at hb
    have hc : (coefficient s : ℝ)^2 = if s = 1 then 961/1024 else
        if bitWeight s % 2 = 0 then 0 else 1/1024 := by
      split_ifs at hb ⊢
      all_goals
        have hc := congrArg (fun q : ℚ => (q : ℝ)) hb
        norm_num only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] at hc
        exact hc

    rw [hc]
    have hmod := Nat.mod_lt (bitWeight s) (by decide : 0 < 2)
    by_cases h1 : s = 1
    · simp [h1]
    · by_cases h0 : bitWeight s % 2 = 0
      · simp [h1, h0, entropyAtom, logTwo]
      · have hodd : bitWeight s % 2 = 1 := by omega
        simp [h1, hodd]

  have hheavy : ((Finset.range 128).filter (fun s => s = 1)).card = 1 := by decide +kernel

  unfold spectralEntropy

  rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib]

  rw [← Finset.sum_filter, ← Finset.sum_filter]

  simp only [Finset.sum_const, hheavy, odd_subset_count, nsmul_eq_mul, Nat.cast_one,
    one_mul, entropyAtom, logTwo_one_over_1024]
  ring

theorem nearDictator_entropy_lower : (63/1024 : ℝ)*10 ≤ spectralEntropy := by
  rw [nearDictator_entropy]
  have hl : logTwo (961/1024) < 0 := by
    exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num))
      (Real.log_pos (by norm_num))
  nlinarith

/-- A coarse exact log bound suffices to refute even the looser old enclosure. -/
theorem logTwo_normalizer_upper (z : ℝ) (hz : 0 < z) (hz' : z ≤ 720827/1000000) :
    logTwo z < -46/100 := by
  have hpow : (720827/1000000 : ℝ) < (49/50 : ℝ)^16 := by norm_num
  have hlog := Real.log_lt_log hz (lt_of_le_of_lt hz' hpow)
  rw [Real.log_pow] at hlog
  have hsmall := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49/50)
  have hlogz : Real.log z < -8/25 := by linarith
  have hl2 : Real.log 2 < 694/1000 := by linarith [Real.log_two_lt_d9]
  unfold logTwo
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  linarith

theorem nearDictator_refutes_offset (z : ℝ) (hz : 0 < z) (hz' : z ≤ 720827/1000000) :
    ¬ spectralEntropy ≤ (49103/10000 : ℝ) * (centeredInfluence : ℝ) + logTwo z := by
  have hl := logTwo_normalizer_upper z hz hz'
  have he := nearDictator_entropy_lower
  have hd : (centeredInfluence : ℝ) = 7/32 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) nearDictator_D
    norm_num at h ⊢
    exact h
  rw [hd]
  linarith

/-- The one-bit dictator and its actual two-point transform. -/
def dictatorCoefficient (s : ℕ) : ℚ :=
  (((List.range 2).map (fun x => spin x 0 * walsh s x)).sum : ℤ) / 2

def dictatorInfluence : ℚ :=
  ((List.range 2).countP (fun x => decide (spin x 0 ≠ spin (x ^^^ 1) 0)) : ℚ) / 2

def dictatorD : ℚ := min dictatorInfluence (1-dictatorInfluence)
noncomputable def dictatorH : ℝ :=
  entropyAtom ((dictatorCoefficient 0 : ℝ)^2) + entropyAtom ((dictatorCoefficient 1 : ℝ)^2)

theorem dictator_exact_transform : dictatorCoefficient 0 = 0 ∧ dictatorCoefficient 1 = 1 := by
  decide +kernel

theorem dictator_balanced_H_D : dictatorCoefficient 0 = 0 ∧ dictatorH = 0 ∧ dictatorD = 0 := by
  refine ⟨dictator_exact_transform.1, ?_, ?_⟩
  · simp [dictatorH, dictator_exact_transform.1, dictator_exact_transform.2, entropyAtom, logTwo]
  · decide +kernel

theorem dictator_refutes_offset (C z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    ¬ dictatorH ≤ C * (dictatorD : ℝ) + logTwo z := by
  have hl : logTwo z < 0 := div_neg_of_neg_of_pos (Real.log_neg hz hz')
    (Real.log_pos (by norm_num))
  simp only [dictator_balanced_H_D.2.1, dictator_balanced_H_D.2.2, Rat.cast_zero, mul_zero,
    zero_add]
  exact not_le.mpr hl

theorem certified_normalizer_rational_lt_one : (720708 : ℚ)/1000000 < 1 := by norm_num

/-- Character and expectation on the actual Boolean cube, for the repair condition. -/
def character {n : ℕ} (U : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ U, if x i then -1 else 1

def expectation {n : ℕ} (f : (Fin n → Bool) → ℚ) : ℚ :=
  (∑ x, f x) / (2^n : ℚ)

def fourier {n : ℕ} (f : (Fin n → Bool) → ℚ) (U : Finset (Fin n)) : ℚ :=
  expectation (fun x => character U x * f x)

def centerMask {n : ℕ} (α : Fin n → ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 1/2 < α i)

/-- Balance required after parity centering: E[χ_U f]=0, equivalently f̂(U)=0. -/
def CenteredBalanced {n : ℕ} (f : (Fin n → Bool) → ℚ) (α : Fin n → ℚ) : Prop :=
  expectation (fun x => character (centerMask α) x * f x) = 0

theorem repaired_balanced_condition {n : ℕ} (f : (Fin n → Bool) → ℚ) (α : Fin n → ℚ) :
    CenteredBalanced f α ↔ fourier f (centerMask α) = 0 := Iff.rfl

theorem small_influences_centerMask_empty {n : ℕ} (α : Fin n → ℚ)
    (hα : ∀ i, α i ≤ 1/2) : centerMask α = ∅ := by
  ext i
  simp only [centerMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  exact not_lt.mpr (hα i)

/-- Balance AND influences ≤ 1/2 suffice; the latter alone does not assert balance. -/
theorem balanced_small_influences_centered {n : ℕ} (f : (Fin n → Bool) → ℚ)
    (α : Fin n → ℚ) (hbal : expectation f = 0) (hα : ∀ i, α i ≤ 1/2) :
    CenteredBalanced f α := by
  unfold CenteredBalanced
  rw [small_influences_centerMask_empty α hα]
  simpa [character] using hbal

theorem nearDictator_centerMask : centerMask (fun i : Fin 7 => influence i) = {0} := by
  ext i
  simp only [centerMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, nearDictator_influences i]
  by_cases h : i = 0
  · subst i; norm_num
  · have hv : i.val ≠ 0 := by simpa using h
    norm_num [hv, h]

theorem nearDictator_centered_mean_nonzero : coefficient 1 = 31/32 ∧ coefficient 1 ≠ 0 := by
  decide +kernel

theorem dictator_centered_mean_nonzero : dictatorCoefficient 1 ≠ 0 := by
  rw [dictator_exact_transform.2]
  norm_num

#print axioms c_step
#print axioms c_atom_difference
#print axioms harmonic_three_terms
#print axioms harmonic_atom_cancellation
#print axioms S_step
#print axioms S_difference
#print axioms c_lt_one
#print axioms S_strict_step
#print axioms harmonic_increment_add_atom
#print axioms central_binomial_odd_correction
#print axioms S_small_values
#print axioms mehler_dirichlet_polynomial_identity
#print axioms mehler_dirichlet_polynomial_nonneg
#print axioms integer_gate_normalizer
#print axioms nearDictator_eq_fast
#print axioms walshNumerator_eq_fast
#print axioms nearDictator_walsh_table
#print axioms nearDictator_no_ties
#print axioms nearDictator_balanced
#print axioms nearDictator_influences
#print axioms nearDictator_essential
#print axioms nearDictator_D
#print axioms odd_subset_count
#print axioms nearDictator_squared_coefficient
#print axioms witness_parseval_arithmetic
#print axioms logTwo_one_over_1024
#print axioms nearDictator_entropy
#print axioms nearDictator_entropy_lower
#print axioms logTwo_normalizer_upper
#print axioms nearDictator_refutes_offset
#print axioms dictator_exact_transform
#print axioms dictator_balanced_H_D
#print axioms dictator_refutes_offset
#print axioms certified_normalizer_rational_lt_one
#print axioms repaired_balanced_condition
#print axioms small_influences_centerMask_empty
#print axioms balanced_small_influences_centered
#print axioms nearDictator_centerMask
#print axioms nearDictator_centered_mean_nonzero
#print axioms dictator_centered_mean_nonzero

end FEICertified
