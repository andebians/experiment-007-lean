/-
Experiment 007, revision 5: finite boxes, the constant tail and bounded-height uniqueness from
the maximum form `AbcMax j K` (an explicit hypothesis; see `Decode5/MaxForm.lean`).

* `maxBox K z = max(3·K·H(z), 9·H(z)²)`: for `n ≥ 7` every preimage is `(a/q, b/q)` with a primitive
  triple in `[-B, B]² × [1, B]`, `B = maxBox K z`, satisfying `M^n ≤ 3·K·H(z)` or
  `M^(n-6) ≤ 9·H(z)²` (`preimage_in_maxBox`, `image_iff_maxBox`).
* Constant tail: if `3K < 2^n`, `4·H(z) < 2^n` and `3^(j+2)·H(z)^(j+2) < 2^(n(j+1)-(3j+6))`, every
  preimage lies in `{-1,0,1}²` (`small_preimage_max`); hence the value sets `{-4,…,4}` (odd `n`)
  and `{0,1,3,4}` (even `n`) and, for odd `n`, uniqueness of the preimage without the injectivity
  hypothesis.
* Explicit thresholds: with `H(z) < 2^L`, it suffices that `3K < 2^n` and `n ≥ 2L + 10` (level
  `j = 0`), or `3K < 2^n` and `(L + 5)(j + 2) ≤ n (j + 1)` (level `j`).  Revision 4 needed
  `n ≥ 10 + T_2(90) + 2L`, a sum of the abc term and the height term; here they enter through a
  maximum.

No `sorry`, no axioms.
-/
import Decode5.MaxForm

namespace Decode007

open Decode007.Hyp

/-! ### The finite box -/

/-- The box bound of the maximum form at level `j = 0`: `max(3·K·H(z), 9·H(z)²)`. -/
def maxBox (K : ℕ) (z : ℚ) : ℕ :=
  max (3 * K * max z.num.natAbs z.den) (9 * (max z.num.natAbs z.den) ^ 2)

/-- **Every preimage lies in the box** (`n ≥ 7`), with the two-branch bound on `M`. -/
theorem preimage_in_maxBox {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 7 ≤ n)
    (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z) :
    ∃ a ∈ Finset.Icc (-(maxBox K z : ℤ)) (maxBox K z),
    ∃ b ∈ Finset.Icc (-(maxBox K z : ℤ)) (maxBox K z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (maxBox K z),
      x = a / q ∧ y = b / q ∧ Int.gcd (Int.gcd a b) q = 1 ∧
      ((max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max z.num.natAbs z.den ∨
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
          9 * (max z.num.natAbs z.den) ^ 2) := by
  obtain ⟨a, b, q, hq, hx, hy, hcop⟩ := exists_primitive_rep x y
  have hB := eps_one_rat hK hK1 (by omega : 6 ≤ n) x y z h a b q hq hx hy hcop
  have hM : max a.natAbs (max b.natAbs q.natAbs) ≤ maxBox K z := by
    unfold maxBox
    rcases hB with h1 | h1
    · exact ((Nat.le_self_pow (by omega : n ≠ 0) _).trans h1).trans (le_max_left _ _)
    · exact ((Nat.le_self_pow (by omega : n - 6 ≠ 0) _).trans h1).trans (le_max_right _ _)
  have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  generalize maxBox K z = B at hM ⊢
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx, hy, hcop, hB⟩

/-- **Image membership is a finite search** (`n ≥ 7`), restricted to the triples allowed by the
two-branch bound. -/
theorem image_iff_maxBox {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 7 ≤ n) (z : ℚ) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ a ∈ Finset.Icc (-(maxBox K z : ℤ)) (maxBox K z),
    ∃ b ∈ Finset.Icc (-(maxBox K z : ℤ)) (maxBox K z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (maxBox K z),
      ((max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max z.num.natAbs z.den ∨
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
          9 * (max z.num.natAbs z.den) ^ 2) ∧
      ((a : ℚ) / q) ^ n + 3 * ((b : ℚ) / q) ^ n = z := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, ha, b, hb, q, hq, hx, hy, -, hM⟩ := preimage_in_maxBox hK hK1 hn x y z h
    exact ⟨a, ha, b, hb, q, hq, hM, by rw [← hx, ← hy]; exact h⟩
  · rintro ⟨a, -, b, -, q, -, -, h⟩
    exact ⟨a / q, b / q, h⟩

/-! ### The constant tail -/

/-- **Only trivial preimages** (level `j`): if `3K < 2^n`, `4·H(z) < 2^n` and
`3^(j+2)·H(z)^(j+2) < 2^(n(j+1)-(3j+6))`, every rational solution of `x^n + 3 y^n = z` has
`x, y ∈ {-1, 0, 1}`. -/
theorem small_preimage_max {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 3 * K < 2 ^ n) (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z)
    (h4 : 4 * max z.num.natAbs z.den < 2 ^ n)
    (hj : 3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) < 2 ^ (n * (j + 1) - (3 * j + 6))) :
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ x = s ∧ y = t := by
  obtain ⟨a, b, q, hq, hx, hy, hcop⟩ := exists_primitive_rep x y
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hB := maxform_cancelled_large_n hK hn hsmall hq hvpos hcop
    (rat_equation x y z h a b q hq hx hy)
  rw [Int.natAbs_natCast] at hB
  have hM : max a.natAbs (max b.natAbs q.natAbs) < 2 := by
    by_contra hcon
    have h2 : 2 ≤ max a.natAbs (max b.natAbs q.natAbs) := not_lt.mp hcon
    rcases hB with hB | hB
    · have h3 := Nat.pow_le_pow_left h2 n
      omega
    · have h3 := Nat.pow_le_pow_left h2 (n * (j + 1) - (3 * j + 6))
      omega
  have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hq1 : q = 1 := by omega
  refine ⟨a, b, by omega, by omega, ?_, ?_⟩
  · rw [hx, hq1]; simp
  · rw [hy, hq1]; simp

/-- The image is `{-1,0,1}`-generated: membership as a nine-element search. -/
theorem image_iff_small_max {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 3 * K < 2 ^ n) (z : ℚ)
    (h4 : 4 * max z.num.natAbs z.den < 2 ^ n)
    (hj : 3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) < 2 ^ (n * (j + 1) - (3 * j + 6))) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧
      (s : ℚ) ^ n + 3 * (t : ℚ) ^ n = z := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage_max hK hn hsmall x y z h h4 hj
    exact ⟨s, t, hs, ht, h⟩
  · rintro ⟨s, t, -, -, h⟩
    exact ⟨s, t, h⟩

/-- **Constant tail, odd exponents** (level `j`): the value set is `{-4, …, 4}`. -/
theorem image_odd_tail_max {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (z : ℚ)
    (h4 : 4 * max z.num.natAbs z.den < 2 ^ n)
    (hj : 3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) < 2 ^ (n * (j + 1) - (3 * j + 6))) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m := by
  rw [image_iff_small_max hK hn hsmall z h4 hj]
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    refine ⟨s + 3 * t, by omega, by omega, ?_⟩
    rw [← h, odd_pow_small hodd hs, odd_pow_small hodd ht]
    push_cast
    ring
  · rintro ⟨m, h1, h2, rfl⟩
    -- balanced ternary digits of m
    obtain ⟨s, t, hs, ht, hm⟩ : ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧
        (t = -1 ∨ t = 0 ∨ t = 1) ∧ m = s + 3 * t := by
      have hcases : m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨-1, -1, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨0, -1, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨-1, 0, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨-1, 1, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨0, 1, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
    refine ⟨s, t, hs, ht, ?_⟩
    rw [odd_pow_small hodd hs, odd_pow_small hodd ht, hm]
    push_cast
    ring

/-- **Constant tail, even exponents** (level `j`): the value set is `{0, 1, 3, 4}`. -/
theorem image_even_tail_max {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (hsmall : 3 * K < 2 ^ n) (z : ℚ)
    (h4 : 4 * max z.num.natAbs z.den < 2 ^ n)
    (hj : 3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) < 2 ^ (n * (j + 1) - (3 * j + 6))) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) := by
  have hn0 : n ≠ 0 := by omega
  rw [image_iff_small_max hK hn hsmall z h4 hj]
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    rw [even_pow_small heven hn0 hs, even_pow_small heven hn0 ht] at h
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      norm_num at h <;> simp [← h]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by norm_num, by norm_num, by simp [hn0]⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by simp [hn0]⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by simp [hn0]⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩

/-- **Uniqueness in the tail** (level `j`, odd `n`), without the injectivity hypothesis. -/
theorem preimage_unique_tail_max {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n)
    (hodd : Odd n) (hsmall : 3 * K < 2 ^ n) (z : ℚ)
    (h4 : 4 * max z.num.natAbs z.den < 2 ^ n)
    (hj : 3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) < 2 ^ (n * (j + 1) - (3 * j + 6)))
    (x y x' y' : ℚ) (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) :
    x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage_max hK hn hsmall x y z h h4 hj
  obtain ⟨s', t', hs', ht', rfl, rfl⟩ := small_preimage_max hK hn hsmall x' y' z h' h4 hj
  rw [odd_pow_small hodd hs, odd_pow_small hodd ht] at h
  rw [odd_pow_small hodd hs', odd_pow_small hodd ht'] at h'
  have e : (s : ℚ) + 3 * (t : ℚ) = (s' : ℚ) + 3 * (t' : ℚ) := h.trans h'.symm
  have e' : s + 3 * t = s' + 3 * t' := by exact_mod_cast e
  have h1 : s = s' := by omega
  have h2 : t = t' := by omega
  exact ⟨by rw [h1], by rw [h2]⟩

/-! ### Explicit thresholds in terms of `L` with `H(z) < 2^L` -/

theorem four_mul_lt {H L : ℕ} (hL : H < 2 ^ L) : 4 * H < 2 ^ (L + 2) := by
  rw [pow_add]; omega

theorem nine_sq_lt {H L : ℕ} (hL : H < 2 ^ L) : 9 * H ^ 2 < 2 ^ (2 * L + 4) := by
  have h1 : H ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left hL (by norm_num)
  have h2 : (2 : ℕ) ^ (2 * L + 4) = 16 * (2 ^ L) ^ 2 := by
    rw [← pow_mul, pow_add]; ring
  rw [h2]
  omega

/-- `3^(j+2)·H^(j+2) < 2^((L+2)(j+2))` when `H < 2^L`. -/
theorem three_pow_lt {j H L : ℕ} (hL : H < 2 ^ L) :
    3 ^ (j + 2) * H ^ (j + 2) < 2 ^ ((L + 2) * (j + 2)) := by
  have h1 : 3 * H < 2 ^ (L + 2) := by rw [pow_add]; omega
  calc 3 ^ (j + 2) * H ^ (j + 2) = (3 * H) ^ (j + 2) := by rw [mul_pow]
    _ < (2 ^ (L + 2)) ^ (j + 2) := Nat.pow_lt_pow_left h1 (by omega)
    _ = 2 ^ ((L + 2) * (j + 2)) := by rw [← pow_mul]

/-- **Level `j = 0`, explicit:** if `H(z) < 2^L`, `3K < 2^n` and `n ≥ 2L + 10`, every preimage of
`z` lies in `{-1,0,1}²`. -/
theorem small_preimage_explicit {K : ℕ} (hK : AbcMax 0 K) {n L : ℕ}
    (hsmall : 3 * K < 2 ^ n) (hn : 2 * L + 10 ≤ n) (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ x = s ∧ y = t := by
  have h4 : 4 * max z.num.natAbs z.den < 2 ^ n :=
    lt_of_lt_of_le (four_mul_lt hL) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hj : 3 ^ (0 + 2) * (max z.num.natAbs z.den) ^ (0 + 2) <
      2 ^ (n * (0 + 1) - (3 * 0 + 6)) := by
    have e : n * (0 + 1) - (3 * 0 + 6) = n - 6 := by omega
    rw [e]
    calc 3 ^ (0 + 2) * (max z.num.natAbs z.den) ^ (0 + 2)
        = 9 * (max z.num.natAbs z.den) ^ 2 := by norm_num
      _ < 2 ^ (2 * L + 4) := nine_sq_lt hL
      _ ≤ 2 ^ (n - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact small_preimage_max hK (by omega) hsmall x y z h h4 hj

/-- **Level `j`, explicit:** if `H(z) < 2^L`, `3K < 2^n` and `(L + 5)(j + 2) ≤ n (j + 1)`, every
preimage of `z` lies in `{-1,0,1}²`. -/
theorem small_preimage_explicit_j {j K : ℕ} (hK : AbcMax j K) {n L : ℕ}
    (hsmall : 3 * K < 2 ^ n) (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (x y z : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (hL : max z.num.natAbs z.den < 2 ^ L) :
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ x = s ∧ y = t := by
  -- `n ≥ L + 5`: otherwise `n (j+1) ≤ (L+4)(j+1) < (L+5)(j+2)`
  have hnL : L + 5 ≤ n := by
    by_contra hcon
    have h1 : n * (j + 1) ≤ (L + 4) * (j + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (L + 4) * (j + 1) < (L + 5) * (j + 2) := by nlinarith
    omega
  have h4 : 4 * max z.num.natAbs z.den < 2 ^ n :=
    lt_of_lt_of_le (four_mul_lt hL) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hexp : (L + 2) * (j + 2) ≤ n * (j + 1) - (3 * j + 6) := by
    have e : (L + 5) * (j + 2) = (L + 2) * (j + 2) + (3 * j + 6) := by ring
    omega
  have hj : 3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) <
      2 ^ (n * (j + 1) - (3 * j + 6)) :=
    lt_of_lt_of_le (three_pow_lt hL) (Nat.pow_le_pow_right (by norm_num) hexp)
  have hn2 : 2 ≤ n := by omega
  exact small_preimage_max hK hn2 hsmall x y z h h4 hj

/-- **Bounded-height uniqueness, level `j = 0`:** for odd `n` with `3K < 2^n` and `n ≥ 2L + 10`,
two preimages of a `z` with `H(z) < 2^L` coincide.  No injectivity hypothesis is used. -/
theorem preimage_unique_explicit {K : ℕ} (hK : AbcMax 0 K) {n L : ℕ} (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (hn : 2 * L + 10 ≤ n) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) (x y x' y' : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage_explicit hK hsmall hn x y z h hL
  obtain ⟨s', t', hs', ht', rfl, rfl⟩ := small_preimage_explicit hK hsmall hn x' y' z h' hL
  rw [odd_pow_small hodd hs, odd_pow_small hodd ht] at h
  rw [odd_pow_small hodd hs', odd_pow_small hodd ht'] at h'
  have e : (s : ℚ) + 3 * (t : ℚ) = (s' : ℚ) + 3 * (t' : ℚ) := h.trans h'.symm
  have e' : s + 3 * t = s' + 3 * t' := by exact_mod_cast e
  have h1 : s = s' := by omega
  have h2 : t = t' := by omega
  exact ⟨by rw [h1], by rw [h2]⟩

/-- **Bounded-height uniqueness, level `j`:** for odd `n` with `3K < 2^n` and
`(L + 5)(j + 2) ≤ n (j + 1)`, two preimages of a `z` with `H(z) < 2^L` coincide. -/
theorem preimage_unique_explicit_j {j K : ℕ} (hK : AbcMax j K) {n L : ℕ} (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) (x y x' y' : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage_explicit_j hK hsmall hn x y z h hL
  obtain ⟨s', t', hs', ht', rfl, rfl⟩ := small_preimage_explicit_j hK hsmall hn x' y' z h' hL
  rw [odd_pow_small hodd hs, odd_pow_small hodd ht] at h
  rw [odd_pow_small hodd hs', odd_pow_small hodd ht'] at h'
  have e : (s : ℚ) + 3 * (t : ℚ) = (s' : ℚ) + 3 * (t' : ℚ) := h.trans h'.symm
  have e' : s + 3 * t = s' + 3 * t' := by exact_mod_cast e
  have h1 : s = s' := by omega
  have h2 : t = t' := by omega
  exact ⟨by rw [h1], by rw [h2]⟩

/-- **Bounded-height image, level `j = 0`, odd `n`:** for `3K < 2^n` and `n ≥ 2L + 10`, a `z` with
`H(z) < 2^L` is a value iff `z ∈ {-4, …, 4}`. -/
theorem image_odd_explicit {K : ℕ} (hK : AbcMax 0 K) {n L : ℕ} (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (hn : 2 * L + 10 ≤ n) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m := by
  have h4 : 4 * max z.num.natAbs z.den < 2 ^ n :=
    lt_of_lt_of_le (four_mul_lt hL) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hj : 3 ^ (0 + 2) * (max z.num.natAbs z.den) ^ (0 + 2) <
      2 ^ (n * (0 + 1) - (3 * 0 + 6)) := by
    have e : n * (0 + 1) - (3 * 0 + 6) = n - 6 := by omega
    rw [e]
    calc 3 ^ (0 + 2) * (max z.num.natAbs z.den) ^ (0 + 2)
        = 9 * (max z.num.natAbs z.den) ^ 2 := by norm_num
      _ < 2 ^ (2 * L + 4) := nine_sq_lt hL
      _ ≤ 2 ^ (n - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact image_odd_tail_max hK (by omega) hodd hsmall z h4 hj

/-- **Bounded-height image, level `j = 0`, even `n`:** for `3K < 2^n` and `n ≥ 2L + 10`, a `z`
with `H(z) < 2^L` is a value iff `z ∈ {0, 1, 3, 4}`. -/
theorem image_even_explicit {K : ℕ} (hK : AbcMax 0 K) {n L : ℕ} (heven : Even n)
    (hsmall : 3 * K < 2 ^ n) (hn : 2 * L + 10 ≤ n) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) := by
  have h4 : 4 * max z.num.natAbs z.den < 2 ^ n :=
    lt_of_lt_of_le (four_mul_lt hL) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hj : 3 ^ (0 + 2) * (max z.num.natAbs z.den) ^ (0 + 2) <
      2 ^ (n * (0 + 1) - (3 * 0 + 6)) := by
    have e : n * (0 + 1) - (3 * 0 + 6) = n - 6 := by omega
    rw [e]
    calc 3 ^ (0 + 2) * (max z.num.natAbs z.den) ^ (0 + 2)
        = 9 * (max z.num.natAbs z.den) ^ 2 := by norm_num
      _ < 2 ^ (2 * L + 4) := nine_sq_lt hL
      _ ≤ 2 ^ (n - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact image_even_tail_max hK (by omega) heven hsmall z h4 hj

/-- The two inequalities that the level-`j` statements need, from `H(z) < 2^L` and
`(L + 5)(j + 2) ≤ n (j + 1)` (as in the proof of `small_preimage_explicit_j`). -/
theorem explicit_j_bounds {j n L : ℕ} (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    2 ≤ n ∧ 4 * max z.num.natAbs z.den < 2 ^ n ∧
      3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) < 2 ^ (n * (j + 1) - (3 * j + 6)) := by
  have hnL : L + 5 ≤ n := by
    by_contra hcon
    have h1 : n * (j + 1) ≤ (L + 4) * (j + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (L + 4) * (j + 1) < (L + 5) * (j + 2) := by nlinarith
    omega
  have h4 : 4 * max z.num.natAbs z.den < 2 ^ n :=
    lt_of_lt_of_le (four_mul_lt hL) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hexp : (L + 2) * (j + 2) ≤ n * (j + 1) - (3 * j + 6) := by
    have e : (L + 5) * (j + 2) = (L + 2) * (j + 2) + (3 * j + 6) := by ring
    omega
  exact ⟨by omega, h4,
    lt_of_lt_of_le (three_pow_lt hL) (Nat.pow_le_pow_right (by norm_num) hexp)⟩

/-- **Bounded-height image, level `j`, odd `n`:** for `3K < 2^n` and
`(L + 5)(j + 2) ≤ n (j + 1)`, a `z` with `H(z) < 2^L` is a value iff `z ∈ {-4, …, 4}`. -/
theorem image_odd_explicit_j {j K : ℕ} (hK : AbcMax j K) {n L : ℕ} (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m := by
  obtain ⟨hn2, h4, hj⟩ := explicit_j_bounds hn z hL
  exact image_odd_tail_max hK hn2 hodd hsmall z h4 hj

/-- **Bounded-height image, level `j`, even `n`:** for `3K < 2^n` and
`(L + 5)(j + 2) ≤ n (j + 1)`, a `z` with `H(z) < 2^L` is a value iff `z ∈ {0, 1, 3, 4}`. -/
theorem image_even_explicit_j {j K : ℕ} (hK : AbcMax j K) {n L : ℕ} (heven : Even n)
    (hsmall : 3 * K < 2 ^ n) (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) := by
  obtain ⟨hn2, h4, hj⟩ := explicit_j_bounds hn z hL
  exact image_even_tail_max hK hn2 heven hsmall z h4 hj

/-! ### The lower bound: the threshold is at least `L + 2`

`x = y = 1/2` gives `z = 2^(2-n)`, of height `2^(n-2)`, with a preimage outside `{-1,0,1}²`.  So
no statement "every preimage of a `z` with `H(z) < 2^L` lies in `{-1,0,1}²`" can hold for some
`n ≤ L + 1`. -/

theorem half_value (n : ℕ) (hn : 2 ≤ n) :
    (1 / 2 : ℚ) ^ n + 3 * (1 / 2 : ℚ) ^ n = 1 / 2 ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega, div_pow, one_pow, pow_add]
  field_simp
  ring

theorem half_height (n : ℕ) :
    max ((1 / 2 ^ n : ℚ)).num.natAbs (1 / 2 ^ n : ℚ).den = 2 ^ n := by
  have h : (1 / 2 ^ n : ℚ) = ((2 ^ n : ℕ) : ℚ)⁻¹ := by push_cast; ring
  have hpos : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) := by positivity
  rw [h, Rat.inv_natCast_num, Rat.inv_natCast_den, Int.sign_eq_one_of_pos hpos]
  have h2 : (2 ^ n : ℕ) ≠ 0 := by positivity
  simp only [h2, ↓reduceIte, Int.natAbs_one]
  exact max_eq_right Nat.one_le_two_pow

/-- **Sharpness of the slope:** for `2 ≤ n ≤ L + 1` there is a `z` with `H(z) < 2^L` having a
preimage outside `{-1,0,1}²`. -/
theorem threshold_lower_bound {n L : ℕ} (hn : 2 ≤ n) (hnL : n ≤ L + 1) :
    ∃ z : ℚ, max z.num.natAbs z.den < 2 ^ L ∧
      ∃ x y : ℚ, x ^ n + 3 * y ^ n = z ∧
        ¬ ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ x = s ∧ y = t := by
  refine ⟨1 / 2 ^ (n - 2), ?_, 1 / 2, 1 / 2, half_value n hn, ?_⟩
  · rw [half_height]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · rintro ⟨s, t, hs, -, hx, -⟩
    rcases hs with rfl | rfl | rfl <;> norm_num at hx

end Decode007
