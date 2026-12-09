/-
Experiment 007, revision 2: the "constant tail".  Under the announced abc statement A, once the
exponent `n` is so large that `9 · T_3(90) · H(z)² < 2^(n-6)`, every rational solution of
`x^n + 3 y^n = z` has `x, y ∈ {-1, 0, 1}`; hence the values of height-bounded `z` are exactly
`{-4, …, 4}` for odd `n` and `{0, 1, 3, 4}` for even `n`.

The hypothesis forces `n > 2^2^90`; the statements are formal consequences, not algorithms.
The announced statement is an explicit hypothesis.  No `sorry`, no axioms.
-/
import Decode.Decoding

namespace Decode007

open AbcInequalityRationals.AbcStatement

/-- **Only trivial preimages for large exponents.** -/
theorem small_preimage (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n)
    (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z) (hbig : searchBound z < 2 ^ (n - 6)) :
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ x = s ∧ y = t := by
  obtain ⟨a, b, q, hq, hx, hy, hcop⟩ := exists_primitive_rep x y
  have hB : (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ searchBound z :=
    height_bound_nine_rat hA hn x y z h a b q hq hx hy hcop
  have hM : max a.natAbs (max b.natAbs q.natAbs) < 2 := by
    by_contra hcon
    have h2 : 2 ≤ max a.natAbs (max b.natAbs q.natAbs) := not_lt.mp hcon
    have h3 := Nat.pow_le_pow_left h2 (n - 6)
    exact absurd (lt_of_le_of_lt (h3.trans hB) hbig) (lt_irrefl _)
  have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hq1 : q = 1 := by omega
  refine ⟨a, b, by omega, by omega, ?_, ?_⟩
  · rw [hx, hq1]; simp
  · rw [hy, hq1]; simp

/-- **Image for large exponents, as a nine-element search.** -/
theorem image_iff_small (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n) (z : ℚ)
    (hbig : searchBound z < 2 ^ (n - 6)) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧
      (s : ℚ) ^ n + 3 * (t : ℚ) ^ n = z := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage hA hn x y z h hbig
    exact ⟨s, t, hs, ht, h⟩
  · rintro ⟨s, t, -, -, h⟩
    exact ⟨s, t, h⟩

/-- For odd `n`, `s^n = s` when `s ∈ {-1, 0, 1}`. -/
theorem odd_pow_small {n : ℕ} (hodd : Odd n) {s : ℤ} (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    (s : ℚ) ^ n = s := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  rcases hs with rfl | rfl | rfl
  · simp [hodd.neg_one_pow]
  · simp [hn0]
  · simp

/-- For even `n ≠ 0`, `s^n = s²` when `s ∈ {-1, 0, 1}`. -/
theorem even_pow_small {n : ℕ} (heven : Even n) (hn0 : n ≠ 0) {s : ℤ}
    (hs : s = -1 ∨ s = 0 ∨ s = 1) : (s : ℚ) ^ n = ((s ^ 2 : ℤ) : ℚ) := by
  rcases hs with rfl | rfl | rfl
  · simp [heven.neg_one_pow]
  · simp [hn0]
  · simp

/-- **Constant tail, odd exponents.**  Under A, for odd `n ≥ 6` with
`9 · T_3(90) · H(z)² < 2^(n-6)`: `z` is a value of `x^n + 3 y^n` on ℚ² iff `z ∈ {-4, …, 4}`. -/
theorem image_odd_tail (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n)
    (hodd : Odd n) (z : ℚ) (hbig : searchBound z < 2 ^ (n - 6)) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m := by
  rw [image_iff_small hA hn z hbig]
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

/-- **Constant tail, even exponents.**  Under A, for even `n ≥ 6` with
`9 · T_3(90) · H(z)² < 2^(n-6)`: `z` is a value of `x^n + 3 y^n` on ℚ² iff `z ∈ {0, 1, 3, 4}`. -/
theorem image_even_tail (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n)
    (heven : Even n) (z : ℚ) (hbig : searchBound z < 2 ^ (n - 6)) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) := by
  have hn0 : n ≠ 0 := by omega
  rw [image_iff_small hA hn z hbig]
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


/-! ### An explicit threshold for the tail

If `H(z) < 2^L` then `9 · T_3(90) · H(z)² < 2^(4 + T_2(90) + 2L)`, so the tail hypothesis holds
as soon as `n ≥ 10 + T_2(90) + 2L` (recall `T_2(90) = 2^2^90`). -/

theorem tower_succ' (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := by rw [tower]

theorem searchBound_lt {z : ℚ} {L : ℕ} (hL : max z.num.natAbs z.den < 2 ^ L) :
    searchBound z < 2 ^ (4 + tower 2 90 + 2 * L) := by
  have hK : tower 3 90 = 2 ^ tower 2 90 := tower_succ' 2 90
  unfold searchBound
  rw [hK]
  obtain ⟨t, ht⟩ : ∃ t, t = tower 2 90 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = max z.num.natAbs z.den := ⟨_, rfl⟩
  rw [← ht, ← hH]
  rw [← hH] at hL
  have h1 : H ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left hL (by norm_num)
  have h2 : 9 * 2 ^ t ≤ 16 * 2 ^ t := Nat.mul_le_mul_right _ (by norm_num)
  have h3 : 0 < 16 * 2 ^ t := Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)
  calc 9 * 2 ^ t * H ^ 2 ≤ 16 * 2 ^ t * H ^ 2 := Nat.mul_le_mul_right _ h2
    _ < 16 * 2 ^ t * (2 ^ L) ^ 2 := mul_lt_mul_of_pos_left h1 h3
    _ = 2 ^ (4 + t + 2 * L) := by
        rw [pow_add, pow_add, pow_mul']
        norm_num

/-- **Constant tail, odd exponents, explicit threshold.**  Under A, if `H(z) < 2^L` and `n` is
odd with `n ≥ 10 + T_2(90) + 2L`, then `z` is a value iff `z ∈ {-4, …, 4}`. -/
theorem image_odd_tail_explicit (hA : AbcInequalityRationals.Statement) {n L : ℕ}
    (hodd : Odd n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L)
    (hn : 10 + tower 2 90 + 2 * L ≤ n) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m := by
  have hsb := searchBound_lt hL
  obtain ⟨t, ht⟩ : ∃ t, t = tower 2 90 := ⟨_, rfl⟩
  rw [← ht] at hn hsb
  have h6 : 6 ≤ n := by omega
  have hexp : 4 + t + 2 * L ≤ n - 6 := by omega
  exact image_odd_tail hA h6 hodd z
    (lt_of_lt_of_le hsb (Nat.pow_le_pow_right (by norm_num) hexp))

/-- **Constant tail, even exponents, explicit threshold.**  Under A, if `H(z) < 2^L` and `n` is
even with `n ≥ 10 + T_2(90) + 2L`, then `z` is a value iff `z ∈ {0, 1, 3, 4}`. -/
theorem image_even_tail_explicit (hA : AbcInequalityRationals.Statement) {n L : ℕ}
    (heven : Even n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L)
    (hn : 10 + tower 2 90 + 2 * L ≤ n) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) := by
  have hsb := searchBound_lt hL
  obtain ⟨t, ht⟩ : ∃ t, t = tower 2 90 := ⟨_, rfl⟩
  rw [← ht] at hn hsb
  have h6 : 6 ≤ n := by omega
  have hexp : 4 + t + 2 * L ≤ n - 6 := by omega
  exact image_even_tail hA h6 heven z
    (lt_of_lt_of_le hsb (Nat.pow_le_pow_right (by norm_num) hexp))


/-! ### Uniqueness in the tail without hypothesis I

In the tail every preimage lies in `{-1, 0, 1}²`, and for odd `n` the value `s + 3 t` determines
`(s, t)` there.  So for such `z` the preimage is unique under A alone; the announced injectivity
statement I is not needed.  (For even `n` uniqueness fails: `(x, y)` and `(-x, y)` have the same
value.) -/

/-- **Uniqueness in the tail, under A alone.**  For odd `n ≥ 6` with
`9 · T_3(90) · H(z)² < 2^(n-6)`, two preimages of `z` coincide.  Hypothesis I is not used. -/
theorem preimage_unique_tail (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n)
    (hodd : Odd n) (z : ℚ) (hbig : searchBound z < 2 ^ (n - 6)) (x y x' y' : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage hA hn x y z h hbig
  obtain ⟨s', t', hs', ht', rfl, rfl⟩ := small_preimage hA hn x' y' z h' hbig
  rw [odd_pow_small hodd hs, odd_pow_small hodd ht] at h
  rw [odd_pow_small hodd hs', odd_pow_small hodd ht'] at h'
  have e : (s : ℚ) + 3 * (t : ℚ) = (s' : ℚ) + 3 * (t' : ℚ) := h.trans h'.symm
  have e' : s + 3 * t = s' + 3 * t' := by exact_mod_cast e
  have h1 : s = s' := by omega
  have h2 : t = t' := by omega
  exact ⟨by rw [h1], by rw [h2]⟩

/-- **Uniqueness in the tail, explicit threshold.**  Under A alone, if `H(z) < 2^L` and `n` is
odd with `n ≥ 10 + T_2(90) + 2L`, then two preimages of `z` coincide. -/
theorem preimage_unique_tail_explicit (hA : AbcInequalityRationals.Statement) {n L : ℕ}
    (hodd : Odd n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L)
    (hn : 10 + tower 2 90 + 2 * L ≤ n) (x y x' y' : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' := by
  have hsb := searchBound_lt hL
  obtain ⟨t, ht⟩ : ∃ t, t = tower 2 90 := ⟨_, rfl⟩
  rw [← ht] at hn hsb
  have h6 : 6 ≤ n := by omega
  have hexp : 4 + t + 2 * L ≤ n - 6 := by omega
  exact preimage_unique_tail hA h6 hodd z
    (lt_of_lt_of_le hsb (Nat.pow_le_pow_right (by norm_num) hexp)) x y x' y' h h'


/-! ### Small preimages when the exponent is large compared with the height

A formal inequality only: the hypothesis forces `n > 2^2^90 / lam`. -/

/-- If `H(z) < 2^L` and `(n - 6) · lam ≥ 4 + T_2(90) + 2L`, then every primitive representation
`(a, b, q)` of a preimage of `z` has `max(|a|, |b|, q) < 2^lam`. -/
theorem preimage_lt_two_pow (hA : AbcInequalityRationals.Statement) {n L lam : ℕ}
    (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z) (hL : max z.num.natAbs z.den < 2 ^ L)
    (hprom : 4 + tower 2 90 + 2 * L ≤ (n - 6) * lam)
    (a b q : ℤ) (hq : 0 < q) (hx : x = a / q) (hy : y = b / q)
    (hcop : Int.gcd (Int.gcd a b) q = 1) :
    max a.natAbs (max b.natAbs q.natAbs) < 2 ^ lam := by
  have hsb := searchBound_lt hL
  obtain ⟨t, ht⟩ : ∃ t, t = tower 2 90 := ⟨_, rfl⟩
  rw [← ht] at hprom hsb
  have h6 : 6 ≤ n := by
    by_contra hcon
    have h0 : n - 6 = 0 := by omega
    rw [h0, zero_mul] at hprom
    omega
  have hB : (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ searchBound z :=
    height_bound_nine_rat hA h6 x y z h a b q hq hx hy hcop
  by_contra hcon
  have h2 : 2 ^ lam ≤ max a.natAbs (max b.natAbs q.natAbs) := not_lt.mp hcon
  have h3 : (2 ^ lam) ^ (n - 6) ≤ (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) :=
    Nat.pow_le_pow_left h2 (n - 6)
  have hexp : 4 + t + 2 * L ≤ lam * (n - 6) := by
    rw [Nat.mul_comm lam (n - 6)]
    exact hprom
  have h4 : 2 ^ (4 + t + 2 * L) ≤ (2 ^ lam) ^ (n - 6) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact absurd (lt_of_lt_of_le hsb (h4.trans (h3.trans hB))) (lt_irrefl _)

end Decode007
