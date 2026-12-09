/-
Experiment 007, revision 2: the decoding consequences, as formal statements.

* `preimage_in_box`, `image_iff_box`: under the announced abc statement A and for `n ≥ 7`, a
  rational `z` is a value of `(x, y) ↦ x^n + 3 y^n` on ℚ² if and only if an explicit finite cube
  of integer triples contains a witness.
* `preimage_unique`, `decode`: under the announced injectivity statement I (odd `n ≥ T_6(421)`),
  the witness is the unique preimage.

Both upstream statements are explicit hypotheses.  No `sorry`, no axioms.

The search bound `9 · T_3(90) · H(z)²` is astronomically large (`T_3(90) = 2^2^2^90`); these
statements say that a finite search exists, nothing about feasibility.
-/
import Decode.Sharp

namespace Decode007

open AbcInequalityRationals.AbcStatement

/-! ### Primitive representations -/

/-- Dividing an integer triple with positive last entry by its gcd. -/
theorem exists_primitive (a0 b0 q0 : ℤ) (hq0 : 0 < q0) :
    ∃ a b q d : ℤ, 0 < d ∧ 0 < q ∧ a0 = a * d ∧ b0 = b * d ∧ q0 = q * d ∧
      Int.gcd (Int.gcd a b) q = 1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Nat.gcd (Nat.gcd a0.natAbs b0.natAbs) q0.natAbs := ⟨_, rfl⟩
  have hQ0 : 0 < q0.natAbs := Int.natAbs_pos.mpr hq0.ne'
  have hdpos : 0 < d := by rw [hd]; exact Nat.gcd_pos_of_pos_right _ hQ0
  have hda : d ∣ a0.natAbs := by
    rw [hd]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hdb : d ∣ b0.natAbs := by
    rw [hd]; exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hdq : d ∣ q0.natAbs := by rw [hd]; exact Nat.gcd_dvd_right _ _
  have ia : (d : ℤ) ∣ a0 := Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact hda)
  have ib : (d : ℤ) ∣ b0 := Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact hdb)
  have iq : (d : ℤ) ∣ q0 := Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact hdq)
  obtain ⟨a, ha⟩ := ia
  obtain ⟨b, hb⟩ := ib
  obtain ⟨q, hq⟩ := iq
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
  have hqpos : 0 < q := by
    by_contra hneg
    have hq' : q ≤ 0 := not_lt.mp hneg
    have : (d : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdZ.le hq'
    rw [← hq] at this
    exact absurd hq0 (not_lt.mpr this)
  have hA : a0.natAbs = a.natAbs * d := by
    rw [ha, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_comm _ _
  have hB : b0.natAbs = b.natAbs * d := by
    rw [hb, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_comm _ _
  have hQ : q0.natAbs = q.natAbs * d := by
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_comm _ _
  have h1 : d = Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs * d := by
    have hd' := hd
    rw [hA, hB, hQ, Nat.gcd_mul_right, Nat.gcd_mul_right] at hd'
    exact hd'
  have h2 : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1 := by
    have h3 : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs * d = 1 * d := by
      rw [one_mul]; exact h1.symm
    exact Nat.eq_of_mul_eq_mul_right hdpos h3
  exact ⟨a, b, q, d, hdZ, hqpos, by rw [ha]; ring, by rw [hb]; ring, by rw [hq]; ring, h2⟩

/-- Every pair of rationals has a primitive common-denominator representation. -/
theorem exists_primitive_rep (x y : ℚ) :
    ∃ a b q : ℤ, 0 < q ∧ x = a / q ∧ y = b / q ∧ Int.gcd (Int.gcd a b) q = 1 := by
  have hxd : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have hyd : (0 : ℤ) < (y.den : ℤ) := by exact_mod_cast y.den_pos
  obtain ⟨a, b, q, d, hd, hq, ha, hb, hq0, hg⟩ :=
    exists_primitive (x.num * y.den) (y.num * x.den) (x.den * y.den) (mul_pos hxd hyd)
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hxdQ : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hydQ : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have haQ : (x.num : ℚ) * (y.den : ℚ) = (a : ℚ) * (d : ℚ) := by exact_mod_cast ha
  have hbQ : (y.num : ℚ) * (x.den : ℚ) = (b : ℚ) * (d : ℚ) := by exact_mod_cast hb
  have hqQ0 : (x.den : ℚ) * (y.den : ℚ) = (q : ℚ) * (d : ℚ) := by exact_mod_cast hq0
  have ex : (x.num : ℚ) = x * (x.den : ℚ) := (div_eq_iff hxdQ).mp (Rat.num_div_den x)
  have ey : (y.num : ℚ) = y * (y.den : ℚ) := (div_eq_iff hydQ).mp (Rat.num_div_den y)
  refine ⟨a, b, q, hq, ?_, ?_, hg⟩
  · rw [eq_div_iff hqQ]
    have h1 : x * (q : ℚ) * (d : ℚ) = (a : ℚ) * (d : ℚ) := by
      calc x * (q : ℚ) * (d : ℚ) = x * ((q : ℚ) * (d : ℚ)) := by ring
        _ = x * ((x.den : ℚ) * (y.den : ℚ)) := by rw [hqQ0]
        _ = (x * (x.den : ℚ)) * (y.den : ℚ) := by ring
        _ = (x.num : ℚ) * (y.den : ℚ) := by rw [ex]
        _ = (a : ℚ) * (d : ℚ) := haQ
    exact mul_right_cancel₀ hdQ h1
  · rw [eq_div_iff hqQ]
    have h1 : y * (q : ℚ) * (d : ℚ) = (b : ℚ) * (d : ℚ) := by
      calc y * (q : ℚ) * (d : ℚ) = y * ((q : ℚ) * (d : ℚ)) := by ring
        _ = y * ((x.den : ℚ) * (y.den : ℚ)) := by rw [hqQ0]
        _ = (y * (y.den : ℚ)) * (x.den : ℚ) := by ring
        _ = (y.num : ℚ) * (x.den : ℚ) := by rw [ey]
        _ = (b : ℚ) * (d : ℚ) := hbQ
    exact mul_right_cancel₀ hdQ h1

/-! ### The finite search box -/

/-- The explicit bound `B(z) = 9 · T_3(90) · H(z)²`, `H(z) = max(|num z|, den z)`.
Despite its name this is a natural number that bounds the entries of the box below; it is not a
procedure, and nothing here says that the box can be searched in practice. -/
def searchBound (z : ℚ) : ℕ := 9 * tower 3 90 * (max z.num.natAbs z.den) ^ 2

/-- **Every preimage lies in the box.**  Under A and for `n ≥ 7`, every rational solution of
`x^n + 3 y^n = z` is `(a/q, b/q)` for a primitive integer triple in the cube
`[-B, B]² × [1, B]`, `B = searchBound z`; moreover `max(|a|,|b|,q)^(n-6) ≤ B`. -/
theorem preimage_in_box (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 7 ≤ n)
    (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z) :
    ∃ a ∈ Finset.Icc (-(searchBound z : ℤ)) (searchBound z),
    ∃ b ∈ Finset.Icc (-(searchBound z : ℤ)) (searchBound z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (searchBound z),
      x = a / q ∧ y = b / q ∧ Int.gcd (Int.gcd a b) q = 1 ∧
      (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ searchBound z := by
  obtain ⟨a, b, q, hq, hx, hy, hcop⟩ := exists_primitive_rep x y
  have hB : (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ searchBound z :=
    height_bound_nine_rat hA (by omega : 6 ≤ n) x y z h a b q hq hx hy hcop
  have hM : max a.natAbs (max b.natAbs q.natAbs) ≤ searchBound z :=
    (Nat.le_self_pow (by omega : n - 6 ≠ 0) _).trans hB
  have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  generalize searchBound z = B at hB hM ⊢
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx, hy, hcop, hB⟩

/-- **Image membership is a finite search.**  Under A and for `n ≥ 7`: `z` is a value of
`(x, y) ↦ x^n + 3 y^n` on ℚ² iff some integer triple of the finite cube `[-B, B]² × [1, B]`,
`B = searchBound z`, satisfies `(a/q)^n + 3 (b/q)^n = z`. -/
theorem image_iff_box (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 7 ≤ n) (z : ℚ) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ a ∈ Finset.Icc (-(searchBound z : ℤ)) (searchBound z),
    ∃ b ∈ Finset.Icc (-(searchBound z : ℤ)) (searchBound z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (searchBound z),
      ((a : ℚ) / q) ^ n + 3 * ((b : ℚ) / q) ^ n = z := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, ha, b, hb, q, hq, hx, hy, -, -⟩ := preimage_in_box hA hn x y z h
    exact ⟨a, ha, b, hb, q, hq, by rw [← hx, ← hy]; exact h⟩
  · rintro ⟨a, -, b, -, q, -, h⟩
    exact ⟨a / q, b / q, h⟩

/-! ### Uniqueness from the announced injectivity statement I -/

theorem lt_two_pow' (t : ℕ) : t < 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem le_iterate_two_pow (k t : ℕ) : t ≤ (fun x : ℕ => 2 ^ x)^[k] t := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_two_pow' _).le

/-- The threshold of statement I is at least 7 (so that the box theorem applies). -/
theorem seven_le_of_threshold {n : ℕ} (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) : 7 ≤ n :=
  (show 7 ≤ 421 by norm_num).trans ((le_iterate_two_pow 6 421).trans hN)

/-- **Uniqueness of the preimage** under I, for odd `n ≥ T_6(421)`. -/
theorem preimage_unique (hI : FueterPolyaExplicit.Statement) {n : ℕ} (hodd : Odd n)
    (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) {z x y x' y' : ℚ}
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' := by
  have hinj := hI n hodd hN
  have e : (x, y) = (x', y') := @hinj (x, y) (x', y') (h.trans h'.symm)
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **Decoding under A and I.**  For odd `n ≥ T_6(421)`: `z` is a value iff the finite cube
contains an integer triple `(a, b, q)` with `(a/q)^n + 3 (b/q)^n = z`, and then `(a/q, b/q)` is
the only preimage of `z`. -/
theorem decode (hA : AbcInequalityRationals.Statement) (hI : FueterPolyaExplicit.Statement)
    {n : ℕ} (hodd : Odd n) (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) (z : ℚ) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ a ∈ Finset.Icc (-(searchBound z : ℤ)) (searchBound z),
    ∃ b ∈ Finset.Icc (-(searchBound z : ℤ)) (searchBound z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (searchBound z),
      ((a : ℚ) / q) ^ n + 3 * ((b : ℚ) / q) ^ n = z ∧
      ∀ x y : ℚ, x ^ n + 3 * y ^ n = z → x = a / q ∧ y = b / q := by
  constructor
  · intro hex
    obtain ⟨a, ha, b, hb, q, hq, hz⟩ := (image_iff_box hA (seven_le_of_threshold hN) z).mp hex
    exact ⟨a, ha, b, hb, q, hq, hz, fun x y hxy => preimage_unique hI hodd hN hxy hz⟩
  · rintro ⟨a, -, b, -, q, -, h, -⟩
    exact ⟨a / q, b / q, h⟩


/-! ### The same for every `n ≥ 4` (level `j = 3`) -/

/-- The search bound valid for every `n ≥ 4`: `243 · T_3(126)⁴ · H(z)⁵`. -/
def searchBound4 (z : ℚ) : ℕ := 243 * (tower 3 126) ^ 4 * (max z.num.natAbs z.den) ^ 5

/-- **Every preimage lies in the box, `n ≥ 4`.** -/
theorem preimage_in_box_ge_four (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 4 ≤ n)
    (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z) :
    ∃ a ∈ Finset.Icc (-(searchBound4 z : ℤ)) (searchBound4 z),
    ∃ b ∈ Finset.Icc (-(searchBound4 z : ℤ)) (searchBound4 z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (searchBound4 z),
      x = a / q ∧ y = b / q ∧ Int.gcd (Int.gcd a b) q = 1 ∧
      (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) ≤ searchBound4 z := by
  obtain ⟨a, b, q, hq, hx, hy, hcop⟩ := exists_primitive_rep x y
  have hB : (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) ≤ searchBound4 z :=
    height_bound_ge_four_rat hA hn x y z h a b q hq hx hy hcop
  have hM : max a.natAbs (max b.natAbs q.natAbs) ≤ searchBound4 z :=
    (Nat.le_self_pow (by omega : 4 * n - 15 ≠ 0) _).trans hB
  have hqn : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  generalize searchBound4 z = B at hB hM ⊢
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx, hy, hcop, hB⟩

/-- **Image membership is a finite search, for every `n ≥ 4`.** -/
theorem image_iff_box_ge_four (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 4 ≤ n)
    (z : ℚ) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ a ∈ Finset.Icc (-(searchBound4 z : ℤ)) (searchBound4 z),
    ∃ b ∈ Finset.Icc (-(searchBound4 z : ℤ)) (searchBound4 z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (searchBound4 z),
      ((a : ℚ) / q) ^ n + 3 * ((b : ℚ) / q) ^ n = z := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, ha, b, hb, q, hq, hx, hy, -, -⟩ := preimage_in_box_ge_four hA hn x y z h
    exact ⟨a, ha, b, hb, q, hq, by rw [← hx, ← hy]; exact h⟩
  · rintro ⟨a, -, b, -, q, -, h⟩
    exact ⟨a / q, b / q, h⟩

end Decode007
