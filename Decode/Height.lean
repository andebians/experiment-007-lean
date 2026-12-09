/-
Experiment 007 audit: the height bound for `x^n + 3 y^n = z` over ℚ from the announced
abc statement `AbcInequalityRationals.Statement`, used ONLY as an explicit hypothesis.
No axioms beyond Lean's standard ones, no `sorry`.
-/
import Statements.AbcInequalityRationals
import Statements.FueterPolyaExplicit

namespace Decode007

open AbcInequalityRationals.AbcStatement

/-- The radical of `m` divides `N` as soon as `m` divides a power of `N`. -/
theorem naturalRadical_dvd_of_dvd_pow {m N k : ℕ} (hN : N ≠ 0) (hk : k ≠ 0) (h : m ∣ N ^ k) :
    naturalRadical m ∣ N := by
  unfold naturalRadical
  have hsub : m.primeFactors ⊆ N.primeFactors := by
    have h1 : m.primeFactors ⊆ (N ^ k).primeFactors :=
      Nat.primeFactors_mono h (pow_ne_zero k hN)
    rwa [Nat.primeFactors_pow N hk] at h1
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd N)

theorem naturalRadical_le_of_dvd_pow {m N k : ℕ} (hN : N ≠ 0) (hk : k ≠ 0) (h : m ∣ N ^ k) :
    naturalRadical m ≤ N :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (naturalRadical_dvd_of_dvd_pow hN hk h)

/-- abc at exponent 2 with a generic constant, as a hypothesis shape. -/
def Abc2 (K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (2 : ℕ)

/-- The announced statement at `n = 0` gives `Abc2 (tower 3 90)`. -/
theorem abc2_of_statement (hA : AbcInequalityRationals.Statement) :
    Abc2 ((tower 3 90 : ℕ) : ℝ) := by
  intro a b c ha hb hab hsum
  have h0 := hA 0 a b c ha hb hab hsum
  have e : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast] at h0
  exact h0

theorem one_le_tower_succ (h x : ℕ) : 1 ≤ tower (h + 1) x := by
  rw [tower]
  exact Nat.one_le_two_pow

theorem one_le_K : (1 : ℝ) ≤ ((tower 3 90 : ℕ) : ℝ) := by
  have h : 1 ≤ tower (2 + 1) 90 := one_le_tower_succ 2 90
  exact_mod_cast h

/-- abc for three positive naturals that form a sum in some order. -/
theorem abc_max {K : ℝ} (hK : Abc2 K) (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : Nat.Coprime x y) (h : x + y = z ∨ y + z = x ∨ x + z = y) :
    ((max x (max y z) : ℕ) : ℝ) ≤ K * (naturalRadical (x * y * z) : ℝ) ^ (2 : ℕ) := by
  rcases h with h | h | h
  · subst h
    have hm : max x (max y (x + y)) = x + y := by omega
    rw [hm]
    exact hK x y (x + y) hx hy hxy rfl
  · subst h
    have hxy' : Nat.gcd (y + z) y = 1 := hxy
    have hyz : Nat.Coprime y z := by
      have hd : Nat.gcd y z ∣ Nat.gcd (y + z) y :=
        Nat.dvd_gcd (Nat.dvd_add (Nat.gcd_dvd_left y z) (Nat.gcd_dvd_right y z))
          (Nat.gcd_dvd_left y z)
      rw [hxy'] at hd
      exact Nat.dvd_one.mp hd
    have hm : max (y + z) (max y z) = y + z := by omega
    have e : (y + z) * y * z = y * z * (y + z) := by ring
    rw [hm, e]
    exact hK y z (y + z) hy hz hyz rfl
  · subst h
    have hxy' : Nat.gcd x (x + z) = 1 := hxy
    have hxz : Nat.Coprime x z := by
      have hd : Nat.gcd x z ∣ Nat.gcd x (x + z) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left x z)
          (Nat.dvd_add (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_right x z))
      rw [hxy'] at hd
      exact Nat.dvd_one.mp hd
    have hm : max x (max (x + z) z) = x + z := by omega
    have e : x * (x + z) * z = x * z * (x + z) := by ring
    rw [hm, e]
    exact hK x z (x + z) hx hz hxz rfl

/-- Coprimality of a triple passes to `n`-th powers. -/
theorem gcd3_pow {A B Q : ℕ} (n : ℕ) (h : Nat.gcd (Nat.gcd A B) Q = 1) :
    Nat.gcd (Nat.gcd (A ^ n) (B ^ n)) (Q ^ n) = 1 := by
  by_contra hG
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd hG
  have h1 : p ∣ A := hp.dvd_of_dvd_pow
    ((hpG.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _))
  have h2 : p ∣ B := hp.dvd_of_dvd_pow
    ((hpG.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _))
  have h3 : p ∣ Q := hp.dvd_of_dvd_pow (hpG.trans (Nat.gcd_dvd_right _ _))
  have h4 : p ∣ Nat.gcd (Nat.gcd A B) Q := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
  rw [h] at h4
  exact hp.one_lt.ne' (Nat.dvd_one.mp h4)

/-- `A^n = 3 B^n` has no solution with `B > 0` when `n ≥ 2` (the 3-adic step). -/
theorem no_pow_eq_three_mul_pow {A B n : ℕ} (hn : 2 ≤ n) (hB : 0 < B) (h : A ^ n = 3 * B ^ n) :
    False := by
  have hn0 : n ≠ 0 := by omega
  have hdvd : B ^ n ∣ A ^ n := ⟨3, by rw [h]; ring⟩
  obtain ⟨k, rfl⟩ := (Nat.pow_dvd_pow_iff hn0).mp hdvd
  rw [mul_pow] at h
  have hBn : 0 < B ^ n := pow_pos hB n
  have hk : k ^ n = 3 := by
    have : B ^ n * k ^ n = B ^ n * 3 := by rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_left hBn this
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · rw [zero_pow hn0] at hk; omega
    · rw [one_pow] at hk; omega
  · have h4 : 2 ^ 2 ≤ k ^ n :=
      (Nat.pow_le_pow_right (by norm_num) hn).trans (Nat.pow_le_pow_left hk2 n)
    omega

/-- Degenerate case: `V * (c * W^n) = U * Q^n` with `gcd(W,Q) = 1` and `c ≤ 3`. -/
theorem degenerate {c W Q U V n : ℕ} (_hn : n ≠ 0) (hc0 : 0 < c) (hc : c ≤ 3) (hV : 0 < V)
    (hWQ : Nat.Coprime W Q) (h : V * (c * W ^ n) = U * Q ^ n) :
    W ^ n ≤ max U V ∧ Q ^ n ≤ 3 * max U V := by
  have hcop : Nat.Coprime (W ^ n) (Q ^ n) := Nat.Coprime.pow n n hWQ
  constructor
  · rcases Nat.eq_zero_or_pos U with hU | hU
    · subst hU
      have h0 : V * (c * W ^ n) = 0 := by rw [h]; ring
      have : W ^ n = 0 := by
        rcases Nat.mul_eq_zero.mp h0 with h1 | h1
        · omega
        · rcases Nat.mul_eq_zero.mp h1 with h2 | h2
          · omega
          · exact h2
      rw [this]; exact Nat.zero_le _
    · have hd : W ^ n ∣ U * Q ^ n := ⟨V * c, by rw [← h]; ring⟩
      have hd' : W ^ n ∣ U := hcop.dvd_of_dvd_mul_right hd
      exact (Nat.le_of_dvd hU hd').trans (le_max_left _ _)
  · have hd : Q ^ n ∣ (V * c) * W ^ n := ⟨U, by rw [mul_assoc, h]; ring⟩
    have hd' : Q ^ n ∣ V * c := hcop.symm.dvd_of_dvd_mul_right hd
    have hpos : 0 < V * c := Nat.mul_pos hV hc0
    have h1 : Q ^ n ≤ V * c := Nat.le_of_dvd hpos hd'
    have h2 : V * c ≤ 3 * max U V := by
      have : V ≤ max U V := le_max_right _ _
      nlinarith
    exact h1.trans h2

theorem prod_dvd_pow (U V A B Q n : ℕ) (hn : 2 ≤ n) :
    (V * A ^ n) * (3 * V * B ^ n) * (U * Q ^ n) ∣ (3 * U * V * A * B * Q) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨3 ^ (m + 1) * U ^ (m + 1) * V ^ m, by ring⟩

/-- Main case of the Proposition: all of `a, b, u` nonzero. -/
theorem main_case {K : ℝ} (hK : Abc2 K) (hK0 : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) {a b q u v : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : 0 < q) (hu : u ≠ 0) (hv : 0 < v)
    (hcop : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ n ≤
      27 * K * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 *
        ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ 6 := by
  have hXYZ : v * a ^ n + 3 * v * b ^ n = u * q ^ n := by rw [← h]; ring
  have hX : v * a ^ n ≠ 0 := mul_ne_zero hv.ne' (pow_ne_zero n ha)
  have hZ : u * q ^ n ≠ 0 := mul_ne_zero hu (pow_ne_zero n hq.ne')
  have hgpos : 0 < Int.gcd (v * a ^ n) (3 * v * b ^ n) := Int.gcd_pos_of_ne_zero_left _ hX
  obtain ⟨X', Y', hcop', hXe, hYe⟩ := Int.exists_gcd_one hgpos
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, g = Int.gcd (v * a ^ n) (3 * v * b ^ n) := ⟨_, rfl⟩
  rw [← hgdef] at hXe hYe hgpos
  have hZe : u * q ^ n = (X' + Y') * (g : ℤ) := by linear_combination hXe + hYe - hXYZ
  have hX' : X' ≠ 0 := fun h0 => hX (by rw [hXe, h0, zero_mul])
  have hY' : Y' ≠ 0 := by
    intro h0
    have : 3 * v * b ^ n = 0 := by rw [hYe, h0, zero_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv.ne') (pow_ne_zero n hb) this
  have hZ' : X' + Y' ≠ 0 := fun h0 => hZ (by rw [hZe, h0, zero_mul])
  have hxy : Nat.Coprime X'.natAbs Y'.natAbs := hcop'
  have hor : X'.natAbs + Y'.natAbs = (X' + Y').natAbs ∨
      Y'.natAbs + (X' + Y').natAbs = X'.natAbs ∨
      X'.natAbs + (X' + Y').natAbs = Y'.natAbs := by omega
  have habc := abc_max hK X'.natAbs Y'.natAbs (X' + Y').natAbs (Int.natAbs_pos.mpr hX')
    (Int.natAbs_pos.mpr hY') (Int.natAbs_pos.mpr hZ') hxy hor
  have hXn : v.natAbs * a.natAbs ^ n = X'.natAbs * g := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hXe
  have hYn : 3 * v.natAbs * b.natAbs ^ n = Y'.natAbs * g := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hYe
  have hZn : u.natAbs * q.natAbs ^ n = (X' + Y').natAbs * g := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hZe
  have hA : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hB : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hQ : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hU : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have hV : 0 < v.natAbs := Int.natAbs_pos.mpr hv.ne'
  revert habc hXn hYn hZn hA hB hQ hU hV hcop
  generalize a.natAbs = A
  generalize b.natAbs = B
  generalize q.natAbs = Q
  generalize u.natAbs = U
  generalize v.natAbs = V
  generalize X'.natAbs = x
  generalize Y'.natAbs = y
  generalize (X' + Y').natAbs = z
  intro hcop habc hXn hYn hZn hA hB hQ hU hV
  -- g divides 3 U V
  have hg1 : g ∣ V * A ^ n := ⟨x, by rw [hXn]; ring⟩
  have hg2 : g ∣ 3 * V * B ^ n := ⟨y, by rw [hYn]; ring⟩
  have hg3 : g ∣ U * Q ^ n := ⟨z, by rw [hZn]; ring⟩
  have h1 : g ∣ (3 * U * V) * A ^ n := hg1.trans ⟨3 * U, by ring⟩
  have h2 : g ∣ (3 * U * V) * B ^ n := hg2.trans ⟨U, by ring⟩
  have h3 : g ∣ (3 * U * V) * Q ^ n := hg3.trans ⟨3 * V, by ring⟩
  have h4 : g ∣ Nat.gcd (Nat.gcd ((3 * U * V) * A ^ n) ((3 * U * V) * B ^ n))
      ((3 * U * V) * Q ^ n) := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, gcd3_pow n hcop, mul_one] at h4
  have hUV : 0 < 3 * U * V := Nat.mul_pos (Nat.mul_pos (by norm_num) hU) hV
  have hgle : g ≤ 3 * U * V := Nat.le_of_dvd hUV h4
  -- radical bound
  have hN : 3 * U * V * A * B * Q ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hUV hA) hB) hQ).ne'
  have hdv : x * y * z ∣ (3 * U * V * A * B * Q) ^ n :=
    Dvd.dvd.trans ⟨g ^ 3, by rw [hXn, hYn, hZn]; ring⟩ (prod_dvd_pow U V A B Q n hn)
  have hrad : naturalRadical (x * y * z) ≤ 3 * U * V * A * B * Q :=
    naturalRadical_le_of_dvd_pow hN (by omega) hdv
  -- sizes
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℕ, Mx = max A (max B Q) := ⟨_, rfl⟩
  obtain ⟨Hx, hHx⟩ : ∃ Hx : ℕ, Hx = max U V := ⟨_, rfl⟩
  obtain ⟨mx, hmx⟩ : ∃ mx : ℕ, mx = max x (max y z) := ⟨_, rfl⟩
  rw [← hMx, ← hHx]
  rw [← hmx] at habc
  have hAM : A ≤ Mx := by omega
  have hBM : B ≤ Mx := by omega
  have hQM : Q ≤ Mx := by omega
  have hUH : U ≤ Hx := by omega
  have hVH : V ≤ Hx := by omega
  have hxm : x ≤ mx := by omega
  have hym : y ≤ mx := by omega
  have hzm : z ≤ mx := by omega
  have hM : Mx ^ n ≤ mx * g := by
    rcases (by omega : Mx = A ∨ Mx = B ∨ Mx = Q) with e | e | e
    · rw [e]
      calc A ^ n ≤ V * A ^ n := Nat.le_mul_of_pos_left _ hV
        _ = x * g := hXn
        _ ≤ mx * g := Nat.mul_le_mul_right g hxm
    · rw [e]
      calc B ^ n ≤ (3 * V) * B ^ n := Nat.le_mul_of_pos_left _ (by omega)
        _ = y * g := hYn
        _ ≤ mx * g := Nat.mul_le_mul_right g hym
    · rw [e]
      calc Q ^ n ≤ U * Q ^ n := Nat.le_mul_of_pos_left _ hU
        _ = z * g := hZn
        _ ≤ mx * g := Nat.mul_le_mul_right g hzm
  have hG0 : g ≤ 3 * Hx * Hx :=
    hgle.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hUH) hVH)
  have hR0 : naturalRadical (x * y * z) ≤ 3 * Hx * Hx * (Mx * Mx * Mx) := by
    have e1 : A * B * Q ≤ Mx * Mx * Mx := Nat.mul_le_mul (Nat.mul_le_mul hAM hBM) hQM
    have e2 : 3 * U * V ≤ 3 * Hx * Hx := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hUH) hVH
    calc naturalRadical (x * y * z) ≤ 3 * U * V * A * B * Q := hrad
      _ = (3 * U * V) * (A * B * Q) := by ring
      _ ≤ (3 * Hx * Hx) * (Mx * Mx * Mx) := Nat.mul_le_mul e2 e1
  have f1 : (Mx : ℝ) ^ n ≤ (mx : ℝ) * (g : ℝ) := by exact_mod_cast hM
  have hgR : (g : ℝ) ≤ ((3 * Hx * Hx : ℕ) : ℝ) := by exact_mod_cast hG0
  have hrR : (naturalRadical (x * y * z) : ℝ) ≤ ((3 * Hx * Hx * (Mx * Mx * Mx) : ℕ) : ℝ) := by
    exact_mod_cast hR0
  have hr0 : (0 : ℝ) ≤ (naturalRadical (x * y * z) : ℝ) := Nat.cast_nonneg _
  have hsq : (naturalRadical (x * y * z) : ℝ) ^ (2 : ℕ) ≤
      ((3 * Hx * Hx * (Mx * Mx * Mx) : ℕ) : ℝ) ^ (2 : ℕ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg (hr0.trans hrR) hr0)]
  calc (Mx : ℝ) ^ n ≤ (mx : ℝ) * (g : ℝ) := f1
    _ ≤ (K * (naturalRadical (x * y * z) : ℝ) ^ (2 : ℕ)) * (g : ℝ) :=
        mul_le_mul_of_nonneg_right habc (Nat.cast_nonneg g)
    _ ≤ (K * ((3 * Hx * Hx * (Mx * Mx * Mx) : ℕ) : ℝ) ^ (2 : ℕ)) * ((3 * Hx * Hx : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hK0) hgR (Nat.cast_nonneg g)
          (mul_nonneg hK0 (sq_nonneg _))
    _ = 27 * K * (Hx : ℝ) ^ 6 * (Mx : ℝ) ^ 6 := by push_cast; ring

/-- **Proposition (integer form), for a generic abc constant.**  No coprimality of `u, v` is
needed. -/
theorem height_bound_int {K : ℝ} (hK : Abc2 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 6 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v) (hcop : Int.gcd (Int.gcd a b) q = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ (n - 6) ≤
      27 * K * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 := by
  have hK0 : 0 ≤ K := by linarith
  have hcop' : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1 := hcop
  have hQ : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hV : 0 < v.natAbs := Int.natAbs_pos.mpr hv.ne'
  have hM1 : (1 : ℝ) ≤ ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) := by
    have : 1 ≤ max a.natAbs (max b.natAbs q.natAbs) := by omega
    exact_mod_cast this
  have hH1 : (1 : ℝ) ≤ ((max u.natAbs v.natAbs : ℕ) : ℝ) := by
    have : 1 ≤ max u.natAbs v.natAbs := by omega
    exact_mod_cast this
  -- it suffices to prove the uncancelled inequality
  suffices hmain : ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ n ≤
      27 * K * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 *
        ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ 6 by
    have hsplit : n = (n - 6) + 6 := by omega
    rw [hsplit, pow_add] at hmain
    have hpos : (0 : ℝ) < ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ 6 :=
      pow_pos (by linarith) 6
    have := le_of_mul_le_mul_right hmain hpos
    simpa using this
  -- degenerate cases give M^n ≤ 3 H
  have hdeg : (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * max u.natAbs v.natAbs →
      ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ n ≤
      27 * K * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 *
        ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ 6 := by
    intro hd
    have hd' : ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ n ≤
        3 * ((max u.natAbs v.natAbs : ℕ) : ℝ) := by exact_mod_cast hd
    have hH6 : ((max u.natAbs v.natAbs : ℕ) : ℝ) ≤ ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 :=
      le_self_pow₀ hH1 (by norm_num)
    have hM6 : (1 : ℝ) ≤ ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ 6 :=
      one_le_pow₀ hM1
    have hP : 3 * ((max u.natAbs v.natAbs : ℕ) : ℝ) ≤
        27 * K * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 := by
      have hH60 : (0 : ℝ) ≤ ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hK1) hH60]
    have hP0 : (0 : ℝ) ≤ 27 * K * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 := by positivity
    exact hd'.trans (hP.trans (le_mul_of_one_le_right hP0 hM6))
  have hn0 : n ≠ 0 := by omega
  by_cases hb : b = 0
  · -- b = 0
    subst hb
    apply hdeg
    have hWQ : Nat.Coprime a.natAbs q.natAbs := by simpa using hcop'
    have he : v.natAbs * (1 * a.natAbs ^ n) = u.natAbs * q.natAbs ^ n := by
      have h' : v * a ^ n = u * q ^ n := by rw [← h, zero_pow hn0]; ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h'
    obtain ⟨d1, d2⟩ := degenerate hn0 (by norm_num) (by norm_num) hV hWQ he
    rcases (by simp; omega : max a.natAbs (max (0 : ℤ).natAbs q.natAbs) = a.natAbs ∨
        max a.natAbs (max (0 : ℤ).natAbs q.natAbs) = q.natAbs) with e | e
    · rw [e]; omega
    · rw [e]; exact d2
  by_cases ha : a = 0
  · subst ha
    apply hdeg
    have hWQ : Nat.Coprime b.natAbs q.natAbs := by simpa using hcop'
    have he : v.natAbs * (3 * b.natAbs ^ n) = u.natAbs * q.natAbs ^ n := by
      have h' : v * (3 * b ^ n) = u * q ^ n := by rw [← h, zero_pow hn0]; ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h'
    obtain ⟨d1, d2⟩ := degenerate hn0 (by norm_num) (by norm_num) hV hWQ he
    rcases (by simp; omega : max (0 : ℤ).natAbs (max b.natAbs q.natAbs) = b.natAbs ∨
        max (0 : ℤ).natAbs (max b.natAbs q.natAbs) = q.natAbs) with e | e
    · rw [e]; omega
    · rw [e]; exact d2
  · -- main case; first u ≠ 0 by the 3-adic step
    have hu : u ≠ 0 := by
      intro hu0
      have h0 : a ^ n + 3 * b ^ n = 0 := by
        have h' := h
        rw [hu0, zero_mul] at h'
        exact (mul_eq_zero.mp h').resolve_left hv.ne'
      have h1 : a ^ n = -(3 * b ^ n) := by linarith
      have h2 : a.natAbs ^ n = 3 * b.natAbs ^ n := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h1
      exact no_pow_eq_three_mul_pow (by omega) (Int.natAbs_pos.mpr hb) h2
    exact main_case hK hK0 (by omega) ha hb hq hu hv hcop' h

/-- **Proposition of experiment 007 (README), integer form, from the announced statement A.** -/
theorem height_bound_of_abc (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 7 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v) (hcop : Int.gcd (Int.gcd a b) q = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ (n - 6) ≤
      27 * ((tower 3 90 : ℕ) : ℝ) * ((max u.natAbs v.natAbs : ℕ) : ℝ) ^ 6 := by
  have h6 : 6 ≤ n := by omega
  have hK := abc2_of_statement hA
  exact height_bound_int hK one_le_K h6 hq hv hcop h

/-- **Proposition of experiment 007 (README), rational form.**  `x = a/q`, `y = b/q` with
`q > 0`, `gcd(a,b,q) = 1`, `z = x^n + 3 y^n` written in lowest terms `z.num / z.den`. -/
theorem height_bound_rat (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 7 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ^ (n - 6) ≤
      27 * ((tower 3 90 : ℕ) : ℝ) * ((max z.num.natAbs z.den : ℕ) : ℝ) ^ 6 := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqn : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n hq'
  have hden : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  have e1 : (a : ℚ) ^ n = x ^ n * (q : ℚ) ^ n := by rw [hx, div_pow, div_mul_cancel₀ _ hqn]
  have e2 : (b : ℚ) ^ n = y ^ n * (q : ℚ) ^ n := by rw [hy, div_pow, div_mul_cancel₀ _ hqn]
  have e3 : (z.num : ℚ) = z * (z.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den z)
  have key : ((z.den : ℤ) : ℚ) * ((a : ℚ) ^ n + 3 * (b : ℚ) ^ n) = (z.num : ℚ) * (q : ℚ) ^ n := by
    rw [e1, e2, e3]
    push_cast
    rw [← hxyz]
    ring
  have keyZ : (z.den : ℤ) * (a ^ n + 3 * b ^ n) = z.num * q ^ n := by exact_mod_cast key
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := height_bound_of_abc hA hn hq hvpos hcop keyZ
  rw [Int.natAbs_natCast] at hfin
  exact hfin

end Decode007
