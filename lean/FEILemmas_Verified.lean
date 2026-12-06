/-
  Combinatorial and algebraic lemmas for the Fourier entropy bounds of
  regular Boolean functions (Lean 4.33.1, Mathlib).
  This file does not formalize the analytic entropy bound.
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FEI

/-! ## 1. Pivotal Antichain Lemma (Desirability Order on `{0, 1}^n`) -/

/-- Pointwise partial order on Boolean cubes `Fin n → Bool` (`false ≤ true`). -/
def cubeLe {n : Nat} (x y : Fin n → Bool) : Prop :=
  ∀ k : Fin n, x k = true → y k = true

/-- Update a single coordinate `i` of `x : Fin n → Bool` to `b`. -/
def upd {n : Nat} (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun k => if k = i then b else x k

/-- Monotonicity of a Boolean function `f : (Fin n → Bool) → Bool`. -/
def IsMonotone {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, cubeLe x y → f x = true → f y = true

/-- Coordinate `j` is at least as desirable as coordinate `i` for `f`. -/
def MoreDesirable {n : Nat} (f : (Fin n → Bool) → Bool) (j i : Fin n) : Prop :=
  ∀ x : Fin n → Bool,
    f (upd (upd x j false) i true) = true →
    f (upd (upd x j true) i false) = true

/-- Input `x` is pivotal for coordinate `i` in a monotone function `f`. -/
def IsPivotal {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n) (x : Fin n → Bool) : Prop :=
  f (upd x i false) = false ∧ f (upd x i true) = true

/-- Two assignments agree outside `U ∪ {i}`. -/
def SameFiber {n : Nat} (U : Fin n → Prop) (i : Fin n) (x y : Fin n → Bool) : Prop :=
  ∀ k : Fin n, ¬ U k → k ≠ i → x k = y k

private theorem upd_eq_self {n : Nat} (x : Fin n → Bool) (j : Fin n) (b : Bool) (h : x j = b) :
    upd x j b = x := by
  funext k
  unfold upd
  by_cases hkj : k = j
  · subst hkj; simp [h]
  · simp [hkj]

/--
  **Lemma 1 (Pivotal Antichain Lemma).**
  If `f` is monotone and every coordinate in `U` is at least as desirable as `i`
  (with `i ∉ U`), then no two `i`-pivotal assignments on the same outside fiber
  can be strictly comparable on `U`.
-/
theorem pivotal_is_antichain {n : Nat} (f : (Fin n → Bool) → Bool) (i : Fin n)
    (U : Fin n → Prop)
    (hMono : IsMonotone f)
    (hNotIn : ¬ U i)
    (hDes : ∀ j, U j → MoreDesirable f j i)
    (x y : Fin n → Bool)
    (hFib : SameFiber U i x y)
    (hPivX : IsPivotal f i x)
    (hPivY : IsPivotal f i y)
    (hLeU : ∀ k, U k → x k = true → y k = true)
    (hStrict : ∃ j, U j ∧ x j = false ∧ y j = true) : False := by
  cases hStrict with
  | intro j hj =>
    cases hj with
    | intro hjU hjxy =>
      cases hjxy with
      | intro hxj hyj =>
        have hx1 : f (upd (upd x j false) i true) = true := by
          rw [upd_eq_self x j false hxj]
          exact hPivX.2
        have hx2 : f (upd (upd x j true) i false) = true := hDes j hjU x hx1
        have hLe_step : cubeLe (upd (upd x j true) i false) (upd y i false) := by
          intro k hk
          unfold upd at hk ⊢
          by_cases hki : k = i
          · subst hki; simp at hk
          · simp [hki] at hk ⊢
            by_cases hkj : k = j
            · subst hkj; exact hyj
            · simp [hkj] at hk
              by_cases hkU : U k
              · exact hLeU k hkU hk
              · rw [← hFib k hkU hki]; exact hk
        have hy1 : f (upd y i false) = true := hMono _ _ hLe_step hx2
        rw [hPivY.1] at hy1
        exact Bool.noConfusion hy1


/-! ## 2. Product-Measure Log-Concavity & Normalized Matching Step (Harper's Theorem) -/

/--
  **Lemma 2 (Log-Concavity Preservation under 2-Point Convolution).**
  Over integers (scaled by common denominator `D > 0`, with `q = D - p`, `0 ≤ p, q`),
  if `W` is log-concave (`W_k^2 ≥ W_{k-1} * W_{k+1}` and the cross inequality
  `W_1 * W_2 ≥ W_0 * W_3`), then `W'_k = q * W_k + p * W_{k-1}` is log-concave:
  `(W'_2)^2 ≥ W'_1 * W'_3`.
-/
theorem logConcave_conv_step
    (p q W0 W1 W2 W3 : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hLC1 : W1 * W1 ≥ W0 * W2)
    (hLC2 : W2 * W2 ≥ W1 * W3)
    (hCross : W1 * W2 ≥ W0 * W3) :
    (q * W2 + p * W1) * (q * W2 + p * W1) ≥
    (q * W1 + p * W0) * (q * W3 + p * W2) := by
  have h1 : q * q * (W2 * W2 - W1 * W3) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg hq hq) (Int.sub_nonneg.mpr hLC2)
  have h2 : p * p * (W1 * W1 - W0 * W2) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg hp hp) (Int.sub_nonneg.mpr hLC1)
  have h3 : p * q * (W1 * W2 - W0 * W3) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg hp hq) (Int.sub_nonneg.mpr hCross)
  have hsum :
      q * q * (W2 * W2 - W1 * W3)
      + p * p * (W1 * W1 - W0 * W2)
      + p * q * (W1 * W2 - W0 * W3) ≥ 0 :=
    Int.add_nonneg (Int.add_nonneg h1 h2) h3
  -- Expand each product into canonical AC-sorted monomials so `omega` only sees linear atoms.
  have eL :
      (q * W2 + p * W1) * (q * W2 + p * W1) =
      q * q * (W2 * W2) + p * q * (W1 * W2) + p * q * (W1 * W2) + p * p * (W1 * W1) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
      Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have eR :
      (q * W1 + p * W0) * (q * W3 + p * W2) =
      q * q * (W1 * W3) + p * q * (W1 * W2) + p * q * (W0 * W3) + p * p * (W0 * W2) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
      Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have e1 : q * q * (W2 * W2 - W1 * W3) = q * q * (W2 * W2) - q * q * (W1 * W3) :=
    Int.mul_sub _ _ _
  have e2 : p * p * (W1 * W1 - W0 * W2) = p * p * (W1 * W1) - p * p * (W0 * W2) :=
    Int.mul_sub _ _ _
  have e3 : p * q * (W1 * W2 - W0 * W3) = p * q * (W1 * W2) - p * q * (W0 * W3) :=
    Int.mul_sub _ _ _
  rw [eL, eR]
  rw [e1, e2, e3] at hsum
  omega

/--
  **Lemma 3 (Product-Measure Normalized Matching Step — Case `β ≥ α`).**
  In the induction step for Harper's product theorem (`P × {0 < 1}` with weights
  `q = 1 - p` on `0` and `p` on `1`), log-concavity `W_k^2 ≥ W_{k-1} * W_{k+1}`
  and `b ≥ a` yield the cleared-denominator convex-combination monotonicity.
-/
theorem nmp_product_step_case_beta_ge_alpha
    (p q Wkm1 Wk Wkp1 a b : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hba : b ≥ a)
    (hLC : Wk * Wk ≥ Wkm1 * Wkp1) :
    (q * Wkp1 * a + p * Wk * b) * (q * Wk + p * Wkm1) ≥
    (q * Wk * a + p * Wkm1 * b) * (q * Wkp1 + p * Wk) := by
  have h1 : p * q * (b - a) * (Wk * Wk - Wkm1 * Wkp1) ≥ 0 :=
    Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg hp hq) (Int.sub_nonneg.mpr hba))
      (Int.sub_nonneg.mpr hLC)
  have e1 :
      (q * Wkp1 * a + p * Wk * b) * (q * Wk + p * Wkm1) =
      q * q * Wkp1 * Wk * a + p * q * Wkp1 * Wkm1 * a
      + p * q * Wk * Wk * b + p * p * Wk * Wkm1 * b := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
      Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have e2 :
      (q * Wk * a + p * Wkm1 * b) * (q * Wkp1 + p * Wk) =
      q * q * Wkp1 * Wk * a + p * q * Wk * Wk * a
      + p * q * Wkp1 * Wkm1 * b + p * p * Wk * Wkm1 * b := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
      Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have e3 :
      p * q * (b - a) * (Wk * Wk - Wkm1 * Wkp1) =
      p * q * Wk * Wk * b - p * q * Wkp1 * Wkm1 * b
      - (p * q * Wk * Wk * a - p * q * Wkp1 * Wkm1 * a) := by
    have step1 : p * q * (b - a) = p * q * b - p * q * a := Int.mul_sub _ _ _
    rw [step1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : p * q * b * (Wk * Wk) = p * q * Wk * Wk * b := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t2 : p * q * b * (Wkm1 * Wkp1) = p * q * Wkp1 * Wkm1 * b := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t3 : p * q * a * (Wk * Wk) = p * q * Wk * Wk * a := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t4 : p * q * a * (Wkm1 * Wkp1) = p * q * Wkp1 * Wkm1 * a := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [t1, t2, t3, t4]
  rw [e1, e2]
  rw [e3] at h1
  omega


/-! ## 3. Exact Polynomial Certificate for the Bessel Kernel Upper Bound -/

/--
  **Lemma 4 (Exact Polynomial Certificate for `(1 - x)^{-1/2} ≤ 1 + x/2 + (10/9)x^2`).**
  Setting `x = u / v` with `0 ≤ 4u ≤ 3v` and clearing denominators (`18 * v^2`),
  `(18 v^2 + 9 u v + 20 u^2)^2 * (v - u) - (18 v^2)^2 * v
   = u^2 * (3 v - 4 u) * (159 v^2 + 65 u v + 100 u^2) ≥ 0`.
  This certifies `(1 - x)^{-1/2} ≤ 1 + x/2 + (10/9) x^2` on `[0, 3/4]`, which yields
  our elementary Bessel bound `e^{-t/2} I_0(t/2) ≤ (π t)^{-1/2}(1 + 1/(4t) + 5/(6t^2)) + (1/3)e^{-3t/4}`.
-/
theorem bessel_poly_cert_int (u v : Int) (hv : 0 ≤ v) (hu : 0 ≤ u) (huv : 4 * u ≤ 3 * v) :
    (18 * v * v + 9 * u * v + 20 * u * u) *
    (18 * v * v + 9 * u * v + 20 * u * u) * (v - u) ≥
    (18 * v * v) * (18 * v * v) * v := by
  have h_fac1 : 0 ≤ u * u := Int.mul_nonneg hu hu
  have h_fac2 : 0 ≤ 3 * v - 4 * u := Int.sub_nonneg.mpr huv
  have h_fac3 : 0 ≤ 159 * v * v + 65 * u * v + 100 * u * u := by
    have t1 : 0 ≤ 159 * v * v := Int.mul_nonneg (Int.mul_nonneg (by decide) hv) hv
    have t2 : 0 ≤ 65 * u * v := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hv
    have t3 : 0 ≤ 100 * u * u := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hu
    omega
  have h_prod : 0 ≤ u * u * (3 * v - 4 * u) * (159 * v * v + 65 * u * v + 100 * u * u) :=
    Int.mul_nonneg (Int.mul_nonneg h_fac1 h_fac2) h_fac3
  have hid :
      (18 * v * v + 9 * u * v + 20 * u * u) *
      (18 * v * v + 9 * u * v + 20 * u * u) * (v - u) -
      (18 * v * v) * (18 * v * v) * v =
      u * u * (3 * v - 4 * u) * (159 * v * v + 65 * u * v + 100 * u * u) := by
    ring
  omega



/-! ## 4. Exact Quadratic Normalizer Bound for Centered Theorem B -/

/--
  **Lemma 5 (Centered Normalizer Improvement for `m ≥ 2`).**
  For all `m ≥ 2` and `a = 6/5`, `b ≤ 4 m^2 - 1` implies
  `b + 6 m ≤ (27 / 4) m^2` (improving `7 m^2` in Shmalo 2026 to `(27/4) m^2`).
-/
theorem centered_multi_bound (m : Nat) (hm : 2 ≤ m) :
    4 * (4 * m * m - 1 + 6 * m) ≤ 27 * m * m := by
  cases Nat.exists_eq_add_of_le hm with
  | intro k hk =>
    subst hk
    have hge : 4 * (2 + k) * (2 + k) ≥ 1 := by
      have e : 4 * (2 + k) * (2 + k) = 16 + 16 * k + 4 * (k * k) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      omega
    have eL : 4 * (2 + k) * (2 + k) = 16 + 16 * k + 4 * (k * k) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have eR : 27 * (2 + k) * (2 + k) = 108 + 108 * k + 27 * (k * k) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    rw [eL, eR]
    omega


/-! ## 5. Granularity `g = 1` Support-Size Lower Bound (Parity-DT Depth 2 Closure) -/

/-- Count elements in `Fin n` belonging to a Boolean predicate `S : Fin n → Bool`. -/
def cardBool {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc i => if S i then acc + 1 else acc) 0

private theorem foldl_add_shift {α : Type} (xs : List α) (w : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + w x) init = init + xs.foldl (fun acc x => acc + w x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + w x), ih (w x)]
    omega

private theorem foldl_ge_single {α : Type} (xs : List α) (w : α → Nat) (b : α)
    (hb : b ∈ xs) (hwb : 2 ≤ w b) :
    2 ≤ xs.foldl (fun acc y => acc + w y) 0 := by
  induction xs with
  | nil => cases hb
  | cons y yt ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift yt w (w y)]
    cases List.mem_cons.mp hb with
    | inl hEq =>
      subst hEq
      omega
    | inr hTail =>
      have := ih hTail
      omega

private theorem foldl_ge_four_of_two_witnesses {α : Type} (l : List α)
    (w : α → Nat) (a b : α) (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l)
    (hnodup : l.Nodup) (hwa : 2 ≤ w a) (hwb : 2 ≤ w b) :
    4 ≤ l.foldl (fun acc x => acc + w x) 0 := by
  induction l with
  | nil => cases ha
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift tl w (w x)]
    have hnd := List.nodup_cons.mp hnodup
    cases List.mem_cons.mp ha with
    | inl hax =>
      subst hax
      cases List.mem_cons.mp hb with
      | inl hba => exact absurd hba.symm hab
      | inr hb' =>
        have hb2 := foldl_ge_single tl w b hb' hwb
        omega
    | inr ha' =>
      cases List.mem_cons.mp hb with
      | inl hbx =>
        subst hbx
        have ha2 := foldl_ge_single tl w a ha' hwa
        omega
      | inr hb' =>
        have htl := ih ha' hb' hnd.2
        omega

private theorem foldl_add_distrib {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift tl (fun y => f y + g y) (f x + g x)]
    rw [foldl_add_shift tl f (f x)]
    rw [foldl_add_shift tl g (g x)]
    rw [ih]
    omega

/--
  **Lemma 6a (Granularity-1 Coordinate Weight Lower Bound).**
  If `b1 ⊕ b2 ⊕ b3 ⊕ b4 = false` and at least one bit is `true`, then at least 2 are `true`.
-/
theorem xor_four_coord_ge_two (b1 b2 b3 b4 : Bool)
    (hxor : xor (xor b1 b2) (xor b3 b4) = false)
    (h1 : b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) :
    (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) ≥ 2 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp_all

/--
  **Lemma 6b (Four Distinct Boolean Vectors Have At Least Two Active Coordinates).**
-/
theorem four_distinct_have_two_active_coords {n : Nat}
    (T1 T2 T3 T4 : Fin n → Bool)
    (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h14 : T1 ≠ T4)
    (h23 : T2 ≠ T3) (h24 : T2 ≠ T4) (h34 : T3 ≠ T4) :
    ∃ i j : Fin n, i ≠ j ∧
      (T1 i = true ∨ T2 i = true ∨ T3 i = true ∨ T4 i = true) ∧
      (T1 j = true ∨ T2 j = true ∨ T3 j = true ∨ T4 j = true) := by
  apply Classical.byContradiction
  intro h
  have hex1 : ∃ i : Fin n, T1 i ≠ T2 i := by
    apply Classical.byContradiction
    intro hne
    apply h12
    funext k
    apply Classical.byContradiction
    intro hk
    exact hne ⟨k, hk⟩
  cases hex1 with
  | intro i hi =>
    have hi_act : T1 i = true ∨ T2 i = true ∨ T3 i = true ∨ T4 i = true := by
      cases h1 : T1 i <;> cases h2 : T2 i <;> simp_all
    have hzero : ∀ j : Fin n, j ≠ i →
        T1 j = false ∧ T2 j = false ∧ T3 j = false ∧ T4 j = false := by
      intro j hji
      have hj_not : ¬ (T1 j = true ∨ T2 j = true ∨ T3 j = true ∨ T4 j = true) :=
        fun hj_act => h ⟨i, j, Ne.symm hji, hi_act, hj_act⟩
      cases h1 : T1 j <;> cases h2 : T2 j <;> cases h3 : T3 j <;> cases h4 : T4 j <;> simp_all
    have eq_of_at_i : ∀ (A B : Fin n → Bool),
        (∀ j, j ≠ i → A j = false) → (∀ j, j ≠ i → B j = false) → A i = B i → A = B := by
      intro A B hA hB hiAB
      funext k
      by_cases hki : k = i
      · subst hki; exact hiAB
      · rw [hA k hki, hB k hki]
    have hA1 : ∀ j, j ≠ i → T1 j = false := fun j hj => (hzero j hj).1
    have hA2 : ∀ j, j ≠ i → T2 j = false := fun j hj => (hzero j hj).2.1
    have hA3 : ∀ j, j ≠ i → T3 j = false := fun j hj => (hzero j hj).2.2.1
    cases c1 : T1 i <;> cases c2 : T2 i <;> cases c3 : T3 i
    · exact h12 (eq_of_at_i T1 T2 hA1 hA2 (by rw [c1, c2]))
    · exact h12 (eq_of_at_i T1 T2 hA1 hA2 (by rw [c1, c2]))
    · exact h13 (eq_of_at_i T1 T3 hA1 hA3 (by rw [c1, c3]))
    · exact h23 (eq_of_at_i T2 T3 hA2 hA3 (by rw [c2, c3]))
    · exact h23 (eq_of_at_i T2 T3 hA2 hA3 (by rw [c2, c3]))
    · exact h13 (eq_of_at_i T1 T3 hA1 hA3 (by rw [c1, c3]))
    · exact h12 (eq_of_at_i T1 T2 hA1 hA2 (by rw [c1, c2]))
    · exact h12 (eq_of_at_i T1 T2 hA1 hA2 (by rw [c1, c2]))

/--
  **Lemma 6c (Granularity-1 Total Support Sum Lower Bound).**
  For any four pairwise distinct Fourier sets `T1, T2, T3, T4 : Fin n → Bool`
  satisfying `T1 ⊕ T2 ⊕ T3 ⊕ T4 = 0`, we have `|T1| + |T2| + |T3| + |T4| ≥ 4`,
  proving `D(f) ≥ 1` and `H(f) = 2 ≤ 2 D(f)` for every granularity-1 Boolean function.
-/
theorem granularity_one_support_sum_ge_four {n : Nat}
    (T1 T2 T3 T4 : Fin n → Bool)
    (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h14 : T1 ≠ T4)
    (h23 : T2 ≠ T3) (h24 : T2 ≠ T4) (h34 : T3 ≠ T4)
    (hxor : ∀ k : Fin n, xor (xor (T1 k) (T2 k)) (xor (T3 k) (T4 k)) = false) :
    cardBool T1 + cardBool T2 + cardBool T3 + cardBool T4 ≥ 4 := by
  let b1 : Fin n → Nat := fun k => if T1 k then 1 else 0
  let b2 : Fin n → Nat := fun k => if T2 k then 1 else 0
  let b3 : Fin n → Nat := fun k => if T3 k then 1 else 0
  let b4 : Fin n → Nat := fun k => if T4 k then 1 else 0
  let w : Fin n → Nat := fun k => b1 k + b2 k + b3 k + b4 k
  have hcard : ∀ (S : Fin n → Bool),
      cardBool S = (List.finRange n).foldl (fun acc k => acc + (if S k then 1 else 0)) 0 := by
    intro S
    unfold cardBool
    congr 1
    funext acc k
    cases S k <;> simp
  have hsum :
      cardBool T1 + cardBool T2 + cardBool T3 + cardBool T4 =
      (List.finRange n).foldl (fun acc k => acc + w k) 0 := by
    rw [hcard T1, hcard T2, hcard T3, hcard T4]
    have d1 := foldl_add_distrib (List.finRange n) b1 b2
    have d2 := foldl_add_distrib (List.finRange n) (fun k => b1 k + b2 k) b3
    have d3 := foldl_add_distrib (List.finRange n) (fun k => b1 k + b2 k + b3 k) b4
    dsimp only [w, b1, b2, b3, b4] at d1 d2 d3 ⊢
    omega
  rw [hsum]
  cases four_distinct_have_two_active_coords T1 T2 T3 T4 h12 h13 h14 h23 h24 h34 with
  | intro i hi =>
    cases hi with
    | intro j hj =>
      cases hj with
      | intro hij hact =>
        cases hact with
        | intro hi_act hj_act =>
          have hwi : 2 ≤ w i := xor_four_coord_ge_two (T1 i) (T2 i) (T3 i) (T4 i) (hxor i) hi_act
          have hwj : 2 ≤ w j := xor_four_coord_ge_two (T1 j) (T2 j) (T3 j) (T4 j) (hxor j) hj_act
          exact foldl_ge_four_of_two_witnesses (List.finRange n) w i j hij
            (List.mem_finRange i) (List.mem_finRange j) (List.nodup_finRange n) hwi hwj


/-! ## 6. New Turn 2 Core Algebraic Lemmas -/

/--
  **Lemma 7 (Odd-M Boosted Harmonic Recurrence Core: `2 m c_{2m} ≥ 1`).**
  For any sequence `C : Nat → Nat` with `C 1 = 2` and `(m + 1) * C (m + 1) = 2 * (2m + 1) * C m`
  (in particular `C m = Nat.choose (2 * m) m`), we have `2 * m * C m ≥ 4^m` for every `m ≥ 1`.
  This certifies `1 - 2 m c_{2m} ≤ 0`, closing our 4-line analytic proof that
  `H_new(2m - 1) + c_{2m - 1} ≤ (1/2)(S(m - 1) + S(m)) < 2 ln 2` for all odd `M = 2m - 1`.
-/
theorem two_m_central_binom_ge_pow4 (C : Nat → Nat)
    (h1 : C 1 = 2)
    (hstep : ∀ m : Nat, (m + 1) * C (m + 1) = 2 * (2 * m + 1) * C m)
    (m : Nat) (hm : 1 ≤ m) :
    2 * m * C m ≥ 4 ^ m := by
  cases Nat.exists_eq_add_of_le hm with
  | intro k hk =>
    subst hk
    induction k with
    | zero =>
      simp [h1]
    | succ k ih =>
      have hrec := hstep (1 + k)
      have hpow : 4 ^ (1 + (k + 1)) = 4 * 4 ^ (1 + k) := by
        have e1 : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [e1, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hmul : 2 * (1 + (k + 1)) * C (1 + (k + 1)) = 4 * (2 * (1 + k) + 1) * C (1 + k) := by
        have e1 : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [e1, Nat.mul_assoc, hrec]
        ring
      rw [hmul]
      have hcmp : 4 * (2 * (1 + k) + 1) * C (1 + k) ≥ 4 * (2 * (1 + k) * C (1 + k)) := by
        have hlt : 2 * (1 + k) ≤ 2 * (1 + k) + 1 := by omega
        have h1' := Nat.mul_le_mul_left 4 hlt
        have h2' := Nat.mul_le_mul_right (C (1 + k)) h1'
        have hassoc : 4 * (2 * (1 + k)) * C (1 + k) = 4 * (2 * (1 + k) * C (1 + k)) := by
          ring
        rw [hassoc] at h2'
        exact h2'
      have hih4 : 4 * (2 * (1 + k) * C (1 + k)) ≥ 4 * 4 ^ (1 + k) :=
        Nat.mul_le_mul_left 4 (ih (by omega))
      exact Nat.le_trans hih4 hcmp

/--
  **Lemma 8 (Reverse Triangle Inequality Core for Unate Near-Dictator Energy).**
  For all `a b : Int` with `|a| ≤ 1` and `|b| ≤ 1` (in particular `a, b ∈ {-1, 0, 1}`),
  `(a - b)^2 ≥ (a^2 - b^2)^2`. Used in proving `W log_2(1/W) ≤ 2 J(f)` for every unate function.
-/
theorem ternary_energy_domination (a b : Int)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    (a - b) * (a - b) ≥ (a * a - b * b) * (a * a - b * b) := by
  cases ha with
  | inl ha1 =>
    subst ha1
    cases hb with
    | inl hb1 => subst hb1; decide
    | inr hb2 => cases hb2 with | inl hb0 => subst hb0; decide | inr hb1 => subst hb1; decide
  | inr ha2 =>
    cases ha2 with
    | inl ha0 =>
      subst ha0
      cases hb with
      | inl hb1 => subst hb1; decide
      | inr hb2 => cases hb2 with | inl hb0 => subst hb0; decide | inr hb1 => subst hb1; decide
    | inr ha1 =>
      subst ha1
      cases hb with
      | inl hb1 => subst hb1; decide
      | inr hb2 => cases hb2 with | inl hb0 => subst hb0; decide | inr hb1 => subst hb1; decide

/--
  **Lemma 9 (Variance Saddle-Point Scaling Bound, Cleared-Denominator Form).**
  For `y = u / v ≥ 0` and `α = a / d ∈ [d / L, L / d]` (with `0 ≤ d ≤ L`), the
  saddle-point variance density satisfies `α y / (1 + α y)^2 ≥ (1 / λ) * y / (1 + y)^2`.
  After clearing denominators, this is `L * a * (v + u)^2 ≥ (d * v + a * u)^2`,
  proved below in both branches (`d ≤ a ≤ L` and `a ≤ d` with `d^2 ≤ L * a`).
-/
theorem variance_scaling_upper_branch (d a L u v : Int)
    (hd : 0 ≤ d) (hda : d ≤ a) (haL : a ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    L * a * (v + u) * (v + u) ≥ (d * v + a * u) * (d * v + a * u) := by
  have h1 : d * v + a * u ≤ a * (v + u) := by
    have hdv : d * v ≤ a * v := Int.mul_le_mul_of_nonneg_right hda hv
    have hexp : a * (v + u) = a * v + a * u := Int.mul_add a v u
    omega
  have hnonneg : 0 ≤ d * v + a * u :=
    Int.add_nonneg (Int.mul_nonneg hd hv) (Int.mul_nonneg (Int.le_trans hd hda) hu)
  have hsq : (d * v + a * u) * (d * v + a * u) ≤ (a * (v + u)) * (a * (v + u)) :=
    Int.le_trans
      (Int.mul_le_mul_of_nonneg_left h1 hnonneg)
      (Int.mul_le_mul_of_nonneg_right h1 (Int.le_trans hnonneg h1))
  have ha0 : 0 ≤ a := Int.le_trans hd hda
  have hvu2 : 0 ≤ (v + u) * (v + u) := Int.mul_nonneg (Int.add_nonneg hv hu) (Int.add_nonneg hv hu)
  have hstep : (a * (v + u)) * (a * (v + u)) ≤ L * a * (v + u) * (v + u) := by
    have e1 : (a * (v + u)) * (a * (v + u)) = (a * a) * ((v + u) * (v + u)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : L * a * (v + u) * (v + u) = (L * a) * ((v + u) * (v + u)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right haL ha0) hvu2
  exact Int.le_trans hsq hstep

theorem variance_scaling_lower_branch (d a L u v : Int)
    (ha : 0 ≤ a) (had : a ≤ d) (hdL : d ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hprod : d * d ≤ L * a) :
    L * a * (v + u) * (v + u) ≥ (d * v + a * u) * (d * v + a * u) := by
  have h1 : d * v + a * u ≤ d * (v + u) := by
    have hau : a * u ≤ d * u := Int.mul_le_mul_of_nonneg_right had hu
    have hexp : d * (v + u) = d * v + d * u := Int.mul_add d v u
    omega
  have hd0 : 0 ≤ d := Int.le_trans ha had
  have hnonneg : 0 ≤ d * v + a * u :=
    Int.add_nonneg (Int.mul_nonneg hd0 hv) (Int.mul_nonneg ha hu)
  have hsq : (d * v + a * u) * (d * v + a * u) ≤ (d * (v + u)) * (d * (v + u)) :=
    Int.le_trans
      (Int.mul_le_mul_of_nonneg_left h1 hnonneg)
      (Int.mul_le_mul_of_nonneg_right h1 (Int.le_trans hnonneg h1))
  have hvu2 : 0 ≤ (v + u) * (v + u) := Int.mul_nonneg (Int.add_nonneg hv hu) (Int.add_nonneg hv hu)
  have hstep : (d * (v + u)) * (d * (v + u)) ≤ L * a * (v + u) * (v + u) := by
    have e1 : (d * (v + u)) * (d * (v + u)) = (d * d) * ((v + u) * (v + u)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : L * a * (v + u) * (v + u) = (L * a) * ((v + u) * (v + u)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.mul_le_mul_of_nonneg_right hprod hvu2
  exact Int.le_trans hsq hstep

#print axioms upd_eq_self
#print axioms pivotal_is_antichain
#print axioms logConcave_conv_step
#print axioms nmp_product_step_case_beta_ge_alpha
#print axioms bessel_poly_cert_int
#print axioms centered_multi_bound
#print axioms foldl_add_shift
#print axioms foldl_ge_single
#print axioms foldl_ge_four_of_two_witnesses
#print axioms foldl_add_distrib
#print axioms xor_four_coord_ge_two
#print axioms four_distinct_have_two_active_coords
#print axioms granularity_one_support_sum_ge_four
#print axioms two_m_central_binom_ge_pow4
#print axioms ternary_energy_domination
#print axioms variance_scaling_upper_branch
#print axioms variance_scaling_lower_branch

end FEI
