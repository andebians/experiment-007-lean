/-
Experiment 007, revision 2: the sharpened bound in its real-exponent form

  M^n ≤ 3^(1+ε) · K_j · |u|^ε · max(|u|,v) · M^(3+3ε),     ε = 1/(j+1),  K_j = tower 3 (12j+90),

obtained from the natural-number form of `Decode/Sharp.lean` by taking `(j+1)`-st roots.
The announced abc statement is an explicit hypothesis.  No `sorry`, no axioms.
-/
import Decode.Sharp

namespace Decode007

open AbcInequalityRationals.AbcStatement

theorem rpow_pow_eq {x : ℝ} (hx : 0 ≤ x) {t : ℝ} {m k : ℕ} (hk : t * (m : ℝ) = (k : ℝ)) :
    (x ^ t) ^ m = x ^ k := by
  rw [← Real.rpow_natCast (x ^ t) m, ← Real.rpow_mul hx, hk, Real.rpow_natCast]

/-- The real-exponent form follows from the natural-number form (take `(j+1)`-st roots). -/
theorem real_form_of_nat_form {j n M K U H : ℕ}
    (hN : M ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (U * H ^ (j + 1)) * M ^ (3 * j + 6)) :
    (M : ℝ) ^ n ≤ (3 : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * (K : ℝ) *
      (U : ℝ) ^ (1 / ((j : ℝ) + 1)) * (H : ℝ) * (M : ℝ) ^ (3 + 3 / ((j : ℝ) + 1)) := by
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hU0 : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h30 : (0 : ℝ) ≤ 3 := by norm_num
  have e1 : (1 + 1 / ((j : ℝ) + 1)) * ((j + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ hj]
    ring
  have e2 : (1 / ((j : ℝ) + 1)) * ((j + 1 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
    push_cast
    rw [div_mul_cancel₀ _ hj]
  have e3 : (3 + 3 / ((j : ℝ) + 1)) * ((j + 1 : ℕ) : ℝ) = ((3 * j + 6 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, div_mul_cancel₀ _ hj]
    ring
  have hcast : (M : ℝ) ^ (n * (j + 1)) ≤
      (3 : ℝ) ^ (j + 2) * (K : ℝ) ^ (j + 1) * ((U : ℝ) * (H : ℝ) ^ (j + 1)) *
        (M : ℝ) ^ (3 * j + 6) := by
    exact_mod_cast hN
  have hR : ((M : ℝ) ^ n) ^ (j + 1) ≤
      ((3 : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * (K : ℝ) * (U : ℝ) ^ (1 / ((j : ℝ) + 1)) * (H : ℝ) *
        (M : ℝ) ^ (3 + 3 / ((j : ℝ) + 1))) ^ (j + 1) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, rpow_pow_eq h30 e1, rpow_pow_eq hU0 e2,
      rpow_pow_eq hM0 e3, pow_one, ← pow_mul]
    refine hcast.trans (le_of_eq ?_)
    ring
  have hrhs : (0 : ℝ) ≤ (3 : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * (K : ℝ) *
      (U : ℝ) ^ (1 / ((j : ℝ) + 1)) * (H : ℝ) * (M : ℝ) ^ (3 + 3 / ((j : ℝ) + 1)) := by
    have a1 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) := Real.rpow_nonneg h30 _
    have a2 : (0 : ℝ) ≤ (U : ℝ) ^ (1 / ((j : ℝ) + 1)) := Real.rpow_nonneg hU0 _
    have a3 : (0 : ℝ) ≤ (M : ℝ) ^ (3 + 3 / ((j : ℝ) + 1)) := Real.rpow_nonneg hM0 _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 hK0) a2) hH0) a3
  exact le_of_pow_le_pow_left₀ (by omega : j + 1 ≠ 0) hrhs hR

/-- **Sharpened bound, real-exponent form, level `j`, `u ≠ 0`** (integer data):
`M^n ≤ 3^(1+ε) K_j |u|^ε max(|u|,v) M^(3+3ε)` with `ε = 1/(j+1)`, `K_j = tower 3 (12j+90)`. -/
theorem sharp_height_bound_real (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v) (hu : u ≠ 0)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ n ≤
      (3 : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * ((tower 3 (12 * j + 90) : ℕ) : ℝ) *
        ((u.natAbs : ℕ) : ℝ) ^ (1 / ((j : ℝ) + 1)) * ((max u.natAbs v.natAbs : ℕ) : ℝ) *
        ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ (3 + 3 / ((j : ℝ) + 1)) :=
  real_form_of_nat_form (sharp_height_bound hA j hn hq hv hu hcop h)

/-- **Sharpened bound, real-exponent form, level `j`, rational data, `z ≠ 0`.** -/
theorem sharp_height_bound_real_rat (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (hz : z ≠ 0) (a b q : ℤ)
    (hq : 0 < q) (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ n ≤
      (3 : ℝ) ^ (1 + 1 / ((j : ℝ) + 1)) * ((tower 3 (12 * j + 90) : ℕ) : ℝ) *
        ((z.num.natAbs : ℕ) : ℝ) ^ (1 / ((j : ℝ) + 1)) * ((max z.num.natAbs z.den : ℕ) : ℝ) *
        ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ (3 + 3 / ((j : ℝ) + 1)) :=
  real_form_of_nat_form (sharp_height_bound_rat hA j hn x y z hxyz hz a b q hq hx hy hcop)

end Decode007
