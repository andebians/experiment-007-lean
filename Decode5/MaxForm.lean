/-
Experiment 007, revision 5: the maximum form of the abc inequality and `x^n + 3 y^n = z`.

`AbcMax j K` says: for coprime positive `a + b = c`, `c ≤ K` or `c^(j+1) ≤ rad(abc)^(j+2)`;
equivalently `c ≤ max(K, rad(abc)^(1+ε))` with `ε = 1/(j+1)`.  This is the shape of Theorem A of
the OpenAI manuscript "The abc conjecture" (11 December 2026) and of the formal theorem
`OAI.NumberTheory.ABC.Effective.log_radical_bound` (see `Decode5OAI.lean`, where `AbcMax j K` is
proved for an explicit `K`).

In this file `AbcMax j K` is an explicit hypothesis, for an arbitrary threshold `K`.  The
multiplicative statement `AbcPow j K` of revision 4 follows from it (`abcPow_of_abcMax`), so every
result of revision 4 that is stated for a generic constant applies as well.

Notation in the comments: `x = a/q`, `y = b/q` with `gcd(a,b,q) = 1` and `q > 0`,
`M = max(|a|,|b|,q)`; `z = u/v` (or `v (a^n + 3 b^n) = u q^n` with `v > 0`), `H = max(|u|, v)`.

No `sorry`, no axioms.
-/
import Decode.Sharp
import Decode.Tail

namespace Decode007

open Decode007.Hyp

/-! ### The maximum form of abc -/

/-- abc at level `j` in maximum form with threshold `K`: for coprime positive `a + b = c`, either
`c ≤ K` or `c^(j+1) ≤ rad(abc)^(j+2)`.  Equivalently `c ≤ max(K, rad(abc)^(1 + 1/(j+1)))`. -/
def AbcMax (j K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ≤ K ∨ c ^ (j + 1) ≤ naturalRadical (a * b * c) ^ (j + 2)

/-- A larger threshold is again a valid threshold. -/
theorem abcMax_mono {j K K' : ℕ} (h : AbcMax j K) (hKK : K ≤ K') : AbcMax j K' := by
  intro a b c ha hb hab hc
  rcases h a b c ha hb hab hc with h1 | h1
  · exact Or.inl (h1.trans hKK)
  · exact Or.inr h1

theorem naturalRadical_pos (m : ℕ) : 0 < naturalRadical m := by
  unfold naturalRadical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- The maximum form implies the multiplicative form `AbcPow j K` of revision 4 (`K ≥ 1`). -/
theorem abcPow_of_abcMax {j K : ℕ} (h : AbcMax j K) (hK1 : 1 ≤ K) : AbcPow j K := by
  intro a b c ha hb hab hc
  have hR : 1 ≤ naturalRadical (a * b * c) ^ (j + 2) :=
    Nat.one_le_pow _ _ (naturalRadical_pos _)
  have hK : 1 ≤ K ^ (j + 1) := Nat.one_le_pow _ _ hK1
  rcases h a b c ha hb hab hc with h1 | h1
  · calc c ^ (j + 1) ≤ K ^ (j + 1) := Nat.pow_le_pow_left h1 _
      _ = K ^ (j + 1) * 1 := (mul_one _).symm
      _ ≤ K ^ (j + 1) * naturalRadical (a * b * c) ^ (j + 2) := Nat.mul_le_mul_left _ hR
  · calc c ^ (j + 1) ≤ naturalRadical (a * b * c) ^ (j + 2) := h1
      _ = 1 * naturalRadical (a * b * c) ^ (j + 2) := (one_mul _).symm
      _ ≤ K ^ (j + 1) * naturalRadical (a * b * c) ^ (j + 2) := Nat.mul_le_mul_right _ hK

/-- `AbcMax` for three positive naturals that form a sum in some order. -/
theorem abcMax_max {j K : ℕ} (hK : AbcMax j K) (x y z : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hxy : Nat.Coprime x y) (h : x + y = z ∨ y + z = x ∨ x + z = y) :
    max x (max y z) ≤ K ∨
      (max x (max y z)) ^ (j + 1) ≤ naturalRadical (x * y * z) ^ (j + 2) := by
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

/-! ### The two branches, in natural numbers

The data are those of `sharp_nat_core` (revision 2): `a = a1·e`, `b = b1·e` with `e = gcd(a,b)`;
`u = e^n·u1`; `w = a1^n + 3 b1^n` with `v·|w| = |u1|·q^n`; `g = gcd(a1^n, 3 b1^n) ∈ {1, 3}`;
`(x, y, z) = (|a1|^n, 3|b1|^n, |w|)/g` is the coprime triple, and one of its entries is the sum
of the other two. -/

/-- **The two branches.**  Threshold branch (`max(x,y,z) ≤ K`): `A^n ≤ 3K·U`, `B^n ≤ K·U`,
`Q^n ≤ 3K·V`, and if moreover `3K < 2^n` then `a1, b1 = ±1` and `A^n ≤ U`, `B^n ≤ U`,
`Q^n ≤ 4V`.  Radical branch: the bound of `sharp_nat_core` with constant `1`. -/
theorem maxform_nat_core {j K n e A B A1 B1 Q U U1 V W x y z g : ℕ}
    (hn : 1 ≤ n) (he : 0 < e) (hA1 : 0 < A1) (hB1 : 0 < B1) (hQ : 0 < Q) (hU1 : 0 < U1)
    (hA : A = A1 * e) (hB : B = B1 * e) (hU : U = e ^ n * U1)
    (hVW : V * W = U1 * Q ^ n)
    (hXn : A1 ^ n = x * g) (hYn : 3 * B1 ^ n = y * g) (hZn : W = z * g)
    (hg : g = 1 ∨ g = 3) (hsum : x + y = z ∨ y + z = x ∨ x + z = y)
    (habc : max x (max y z) ≤ K ∨
      (max x (max y z)) ^ (j + 1) ≤ naturalRadical (x * y * z) ^ (j + 2)) :
    ((A ^ n ≤ 3 * K * U ∧ B ^ n ≤ K * U ∧ Q ^ n ≤ 3 * K * V) ∧
      (3 * K < 2 ^ n → A ^ n ≤ U ∧ B ^ n ≤ U ∧ Q ^ n ≤ 4 * V)) ∨
    (max A (max B Q)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (U * (max U V) ^ (j + 1)) * (max A (max B Q)) ^ (3 * j + 6) := by
  rcases habc with hm | hrad
  · left
    have hg3 : g ≤ 3 := by rcases hg with rfl | rfl <;> norm_num
    have hxK : x ≤ K := le_trans (le_max_left _ _) hm
    have hyK : y ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hzK : z ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have heU : e ^ n ≤ U := by rw [hU]; exact Nat.le_mul_of_pos_right _ hU1
    have hA1K : A1 ^ n ≤ 3 * K := by
      rw [hXn]
      calc x * g ≤ K * 3 := Nat.mul_le_mul hxK hg3
        _ = 3 * K := by ring
    have hB1K : B1 ^ n ≤ K := by
      have h3 : 3 * B1 ^ n ≤ 3 * K := by
        rw [hYn]
        calc y * g ≤ K * 3 := Nat.mul_le_mul hyK hg3
          _ = 3 * K := by ring
      omega
    have hWK : W ≤ 3 * K := by
      rw [hZn]
      calc z * g ≤ K * 3 := Nat.mul_le_mul hzK hg3
        _ = 3 * K := by ring
    have hQW : Q ^ n ≤ V * W := by
      rw [hVW]; exact Nat.le_mul_of_pos_left _ hU1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hA, mul_pow]
      exact Nat.mul_le_mul hA1K heU
    · rw [hB, mul_pow]
      exact Nat.mul_le_mul hB1K heU
    · calc Q ^ n ≤ V * W := hQW
        _ ≤ V * (3 * K) := Nat.mul_le_mul_left _ hWK
        _ = 3 * K * V := by ring
    · intro hsmall
      have hA1' : A1 = 1 := by
        by_contra hne
        have h2 : 2 ≤ A1 := by omega
        have := Nat.pow_le_pow_left h2 n
        omega
      have hB1' : B1 = 1 := by
        by_contra hne
        have h2 : 2 ≤ B1 := by omega
        have := Nat.pow_le_pow_left h2 n
        omega
      have e1 : x * g = 1 := by rw [← hXn, hA1', one_pow]
      have e2 : y * g = 3 := by rw [← hYn, hB1', one_pow, mul_one]
      have hzxy : z ≤ x + y := by omega
      have hW4 : W ≤ 4 := by
        rw [hZn]
        calc z * g ≤ (x + y) * g := Nat.mul_le_mul_right _ hzxy
          _ = 4 := by rw [add_mul]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hA, hA1', one_mul]; exact heU
      · rw [hB, hB1', one_mul]; exact heU
      · calc Q ^ n ≤ V * W := hQW
          _ ≤ V * 4 := Nat.mul_le_mul_left _ hW4
          _ = 4 * V := by ring
  · right
    have habc1 : (max x (max y z)) ^ (j + 1) ≤
        1 ^ (j + 1) * naturalRadical (x * y * z) ^ (j + 2) := by
      rw [one_pow, one_mul]; exact hrad
    have h := sharp_nat_core (j := j) (K := 1) hn he hA1 hB1 hQ hU1 hA hB hU hVW hXn hYn hZn hg
      habc1
    rw [one_pow, mul_one] at h
    exact h

/-! ### From integers to the core -/

/-- The arithmetic data of the main case `a, b, u ≠ 0` (the first half of the proof of
`sharp_main_case`, revision 2, with the sum relation of the triple kept). -/
theorem main_case_data {n : ℕ} {a b q u v : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : 0 < q) (hu : u ≠ 0)
    (hcop : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ∃ e A1 B1 U1 W x y z g : ℕ, 0 < e ∧ 0 < A1 ∧ 0 < B1 ∧ 0 < U1 ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ Nat.Coprime x y ∧ (x + y = z ∨ y + z = x ∨ x + z = y) ∧
      a.natAbs = A1 * e ∧ b.natAbs = B1 * e ∧ u.natAbs = e ^ n * U1 ∧
      v.natAbs * W = U1 * q.natAbs ^ n ∧
      A1 ^ n = x * g ∧ 3 * B1 ^ n = y * g ∧ W = z * g ∧ (g = 1 ∨ g = 3) := by
  -- e = gcd(a,b), a = a1 e, b = b1 e
  have hepos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a1, b1, hcop1, hae, hbe⟩ := Int.exists_gcd_one hepos
  obtain ⟨e, hedef⟩ : ∃ e : ℕ, e = Int.gcd a b := ⟨_, rfl⟩
  rw [← hedef] at hae hbe hepos
  have heQ : Nat.Coprime e q.natAbs := by rw [hedef]; exact hcop
  have ha1 : a1 ≠ 0 := fun h0 => ha (by rw [hae, h0, zero_mul])
  have hb1 : b1 ≠ 0 := fun h0 => hb (by rw [hbe, h0, zero_mul])
  have hA : a.natAbs = a1.natAbs * e := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hae
  have hB : b.natAbs = b1.natAbs * e := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hbe
  -- the equation for w = a1^n + 3 b1^n
  have hw : v * ((e : ℤ) ^ n * (a1 ^ n + 3 * b1 ^ n)) = u * q ^ n := by
    rw [← h, hae, hbe]; ring
  have hwn : v.natAbs * (e ^ n * (a1 ^ n + 3 * b1 ^ n).natAbs) = u.natAbs * q.natAbs ^ n := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hw
  have hQ : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  have hcopn : Nat.Coprime (e ^ n) (q.natAbs ^ n) := Nat.Coprime.pow n n heQ
  have hdvdU : e ^ n ∣ u.natAbs :=
    hcopn.dvd_of_dvd_mul_right
      ⟨v.natAbs * (a1 ^ n + 3 * b1 ^ n).natAbs, by rw [← hwn]; ring⟩
  obtain ⟨U1, hU1⟩ := hdvdU
  have hU : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have hen : 0 < e ^ n := pow_pos hepos n
  have hU1pos : 0 < U1 := by
    rcases Nat.eq_zero_or_pos U1 with h0 | h0
    · rw [h0, mul_zero] at hU1; omega
    · exact h0
  have hVW : v.natAbs * (a1 ^ n + 3 * b1 ^ n).natAbs = U1 * q.natAbs ^ n := by
    have h5 : e ^ n * (v.natAbs * (a1 ^ n + 3 * b1 ^ n).natAbs) =
        e ^ n * (U1 * q.natAbs ^ n) := by
      calc e ^ n * (v.natAbs * (a1 ^ n + 3 * b1 ^ n).natAbs)
          = v.natAbs * (e ^ n * (a1 ^ n + 3 * b1 ^ n).natAbs) := by ring
        _ = u.natAbs * q.natAbs ^ n := hwn
        _ = e ^ n * (U1 * q.natAbs ^ n) := by rw [hU1]; ring
    exact Nat.eq_of_mul_eq_mul_left hen h5
  have hWpos : 0 < (a1 ^ n + 3 * b1 ^ n).natAbs := by
    rcases Nat.eq_zero_or_pos (a1 ^ n + 3 * b1 ^ n).natAbs with h0 | h0
    · rw [h0, mul_zero] at hVW
      have := Nat.mul_pos hU1pos (pow_pos hQ n)
      omega
    · exact h0
  have hw0 : a1 ^ n + 3 * b1 ^ n ≠ 0 := Int.natAbs_pos.mp hWpos
  -- the coprime triple
  have hX : a1 ^ n ≠ 0 := pow_ne_zero n ha1
  have hgpos : 0 < Int.gcd (a1 ^ n) (3 * b1 ^ n) := Int.gcd_pos_of_ne_zero_left _ hX
  obtain ⟨X', Y', hcop', hXe, hYe⟩ := Int.exists_gcd_one hgpos
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ, g = Int.gcd (a1 ^ n) (3 * b1 ^ n) := ⟨_, rfl⟩
  rw [← hgdef] at hXe hYe hgpos
  have hZe : a1 ^ n + 3 * b1 ^ n = (X' + Y') * (g : ℤ) := by linear_combination hXe + hYe
  have hX' : X' ≠ 0 := fun h0 => hX (by rw [hXe, h0, zero_mul])
  have hY' : Y' ≠ 0 := by
    intro h0
    have h6 : 3 * b1 ^ n = 0 := by rw [hYe, h0, zero_mul]
    exact mul_ne_zero (by norm_num) (pow_ne_zero n hb1) h6
  have hZ' : X' + Y' ≠ 0 := fun h0 => hw0 (by rw [hZe, h0, zero_mul])
  have hxy : Nat.Coprime X'.natAbs Y'.natAbs := hcop'
  have hor : X'.natAbs + Y'.natAbs = (X' + Y').natAbs ∨
      Y'.natAbs + (X' + Y').natAbs = X'.natAbs ∨
      X'.natAbs + (X' + Y').natAbs = Y'.natAbs := by omega
  have hXn : a1.natAbs ^ n = X'.natAbs * g := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hXe
  have hYn : 3 * b1.natAbs ^ n = Y'.natAbs * g := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hYe
  have hZn : (a1 ^ n + 3 * b1 ^ n).natAbs = (X' + Y').natAbs * g := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hZe
  -- g divides 3
  have hcopAB : Nat.gcd (a1.natAbs ^ n) (b1.natAbs ^ n) = 1 :=
    Nat.Coprime.pow n n (hcop1 : Nat.Coprime a1.natAbs b1.natAbs)
  have hg1 : g ∣ a1.natAbs ^ n := ⟨X'.natAbs, by rw [hXn]; ring⟩
  have hg2 : g ∣ 3 * b1.natAbs ^ n := ⟨Y'.natAbs, by rw [hYn]; ring⟩
  have hg3 : g ∣ 3 := by
    have h4 : g ∣ Nat.gcd (3 * a1.natAbs ^ n) (3 * b1.natAbs ^ n) :=
      Nat.dvd_gcd (hg1.trans (Dvd.intro_left 3 rfl)) hg2
    rw [Nat.gcd_mul_left, hcopAB, mul_one] at h4
    exact h4
  have hg13 : g = 1 ∨ g = 3 := (Nat.dvd_prime Nat.prime_three).mp hg3
  exact ⟨e, a1.natAbs, b1.natAbs, U1, (a1 ^ n + 3 * b1 ^ n).natAbs, X'.natAbs, Y'.natAbs,
    (X' + Y').natAbs, g, hepos, Int.natAbs_pos.mpr ha1, Int.natAbs_pos.mpr hb1, hU1pos,
    Int.natAbs_pos.mpr hX', Int.natAbs_pos.mpr hY', Int.natAbs_pos.mpr hZ', hxy, hor,
    hA, hB, hU1, hVW, hXn, hYn, hZn, hg13⟩

/-- **Main case `a, b, u ≠ 0`, both branches** (generic threshold `K`, level `j`). -/
theorem maxform_main_case {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 1 ≤ n) {a b q u v : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : 0 < q) (hu : u ≠ 0)
    (hcop : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ((a.natAbs ^ n ≤ 3 * K * u.natAbs ∧ b.natAbs ^ n ≤ K * u.natAbs ∧
        q.natAbs ^ n ≤ 3 * K * v.natAbs) ∧
      (3 * K < 2 ^ n → a.natAbs ^ n ≤ u.natAbs ∧ b.natAbs ^ n ≤ u.natAbs ∧
        q.natAbs ^ n ≤ 4 * v.natAbs)) ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  obtain ⟨e, A1, B1, U1, W, x, y, z, g, he, hA1, hB1, hU1, hx, hy, hz, hxy, hsum, hA, hB, hU,
    hVW, hXn, hYn, hZn, hg⟩ := main_case_data ha hb hq hu hcop h
  have hQ : 0 < q.natAbs := Int.natAbs_pos.mpr hq.ne'
  exact maxform_nat_core hn he hA1 hB1 hQ hU1 hA hB hU hVW hXn hYn hZn hg hsum
    (abcMax_max hK x y z hx hy hz hxy hsum)

/-- From three separate bounds to a bound for the maximum. -/
theorem max_pow_le {A B Q U V n c : ℕ} (hA : A ^ n ≤ c * U) (hB : B ^ n ≤ c * U)
    (hQ : Q ^ n ≤ c * V) : (max A (max B Q)) ^ n ≤ c * max U V := by
  have hU : c * U ≤ c * max U V := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hV : c * V ≤ c * max U V := Nat.mul_le_mul_left _ (le_max_right _ _)
  rcases (by omega : max A (max B Q) = A ∨ max A (max B Q) = B ∨ max A (max B Q) = Q) with
    e | e | e
  · rw [e]; exact hA.trans hU
  · rw [e]; exact hB.trans hU
  · rw [e]; exact hQ.trans hV

/-- With `u = 0` and `n ≥ 2`, the equation forces `a = 0` or `b = 0` (the 3-adic step). -/
theorem ab_zero_of_u_zero {n : ℕ} (hn : 2 ≤ n) {a b q u v : ℤ} (hv : 0 < v) (hu : u = 0)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) : a = 0 ∨ b = 0 := by
  by_contra hcon0
  have hcon := not_or.mp hcon0
  have h0 : a ^ n + 3 * b ^ n = 0 := by
    have h' := h
    rw [hu, zero_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left hv.ne'
  have h1 : a ^ n = -(3 * b ^ n) := by linarith
  have h2 : a.natAbs ^ n = 3 * b.natAbs ^ n := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h1
  exact no_pow_eq_three_mul_pow hn (Int.natAbs_pos.mpr hcon.2) h2

/-! ### The two-branch bound, all cases -/

/-- **Maximum form, all cases** (threshold `K ≥ 1`, level `j`, `n ≥ 2`):
`M^n ≤ 3·K·H`, or `M^(n(j+1)) ≤ 3^(j+2)·|u|·H^(j+1)·M^(3j+6)`. -/
theorem maxform_bound {j K : ℕ} (hK : AbcMax j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  have hcop' : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1 := hcop
  have hn0 : n ≠ 0 := by omega
  have h3K : 3 * max u.natAbs v.natAbs ≤ 3 * K * max u.natAbs v.natAbs := by
    calc 3 * max u.natAbs v.natAbs = 3 * 1 * max u.natAbs v.natAbs := by ring
      _ ≤ 3 * K * max u.natAbs v.natAbs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK1)
  by_cases hab : a = 0 ∨ b = 0
  · exact Or.inl ((degenerate_Mn hn0 hv hcop' h hab).trans h3K)
  · have hab' := not_or.mp hab
    by_cases hu : u = 0
    · exact absurd (ab_zero_of_u_zero hn hv hu h) hab
    · rcases maxform_main_case hK (by omega) hab'.1 hab'.2 hq hu hcop' h with
        ⟨⟨h1, h2, h3⟩, -⟩ | h4
      · left
        have h2' : b.natAbs ^ n ≤ 3 * K * u.natAbs :=
          h2.trans (Nat.mul_le_mul_right _ (by omega))
        exact max_pow_le h1 h2' h3
      · exact Or.inr h4

/-- **Maximum form for large exponents** (`3K < 2^n`, no lower bound on `K` needed):
`M^n ≤ 4·H`, or `M^(n(j+1)) ≤ 3^(j+2)·|u|·H^(j+1)·M^(3j+6)`.  The threshold `K` has
disappeared from the conclusion. -/
theorem maxform_bound_large_n {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 3 * K < 2 ^ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 4 * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  have hcop' : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1 := hcop
  have hn0 : n ≠ 0 := by omega
  by_cases hab : a = 0 ∨ b = 0
  · have h1 := degenerate_Mn hn0 hv hcop' h hab
    exact Or.inl (h1.trans (by omega))
  · have hab' := not_or.mp hab
    by_cases hu : u = 0
    · exact absurd (ab_zero_of_u_zero hn hv hu h) hab
    · rcases maxform_main_case hK (by omega) hab'.1 hab'.2 hq hu hcop' h with
        ⟨-, h5⟩ | h4
      · left
        obtain ⟨h1, h2, h3⟩ := h5 hsmall
        exact max_pow_le (h1.trans (by omega)) (h2.trans (by omega)) h3
      · exact Or.inr h4

/-! ### Cancelled forms -/

/-- Cancel `M^(3j+6)` and bound `|u|·H^(j+1)` by `H^(j+2)` (truncated subtraction). -/
theorem cancel_aux {j n M U H : ℕ} (hM : 0 < M) (hUH : U ≤ H) (hH : 0 < H)
    (h : M ^ (n * (j + 1)) ≤ 3 ^ (j + 2) * (U * H ^ (j + 1)) * M ^ (3 * j + 6)) :
    M ^ (n * (j + 1) - (3 * j + 6)) ≤ 3 ^ (j + 2) * H ^ (j + 2) := by
  by_cases hle : 3 * j + 6 ≤ n * (j + 1)
  · have h6 : M ^ (n * (j + 1) - (3 * j + 6)) * M ^ (3 * j + 6) ≤
        (3 ^ (j + 2) * H ^ (j + 2)) * M ^ (3 * j + 6) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
      calc M ^ (n * (j + 1)) ≤ 3 ^ (j + 2) * (U * H ^ (j + 1)) * M ^ (3 * j + 6) := h
        _ ≤ 3 ^ (j + 2) * (H * H ^ (j + 1)) * M ^ (3 * j + 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hUH))
        _ = (3 ^ (j + 2) * H ^ (j + 2)) * M ^ (3 * j + 6) := by ring
    exact Nat.le_of_mul_le_mul_right h6 (pow_pos hM _)
  · have h0 : n * (j + 1) - (3 * j + 6) = 0 := by omega
    rw [h0, pow_zero]
    exact Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hH _)

/-- **Maximum form, cancelled** (threshold `K ≥ 1`, level `j`, `n ≥ 2`):
`M^n ≤ 3·K·H` or `M^(n(j+1) - (3j+6)) ≤ 3^(j+2)·H^(j+2)`.
The exponent `n(j+1) - (3j+6) = (n-3)(j+1) - 3` is positive iff `(n-3)(j+1) ≥ 4`. -/
theorem maxform_cancelled {j K : ℕ} (hK : AbcMax j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max u.natAbs v.natAbs) ^ (j + 2) := by
  have hM : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'; omega
  have hH : 0 < max u.natAbs v.natAbs := by
    have := Int.natAbs_pos.mpr hv.ne'; omega
  rcases maxform_bound hK hK1 hn hq hv hcop h with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (cancel_aux hM (le_max_left _ _) hH h1)

/-- **Maximum form, cancelled, large exponents** (`3K < 2^n`):
`M^n ≤ 4·H` or `M^(n(j+1) - (3j+6)) ≤ 3^(j+2)·H^(j+2)`. -/
theorem maxform_cancelled_large_n {j K : ℕ} (hK : AbcMax j K) {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 3 * K < 2 ^ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 4 * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max u.natAbs v.natAbs) ^ (j + 2) := by
  have hM : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'; omega
  have hH : 0 < max u.natAbs v.natAbs := by
    have := Int.natAbs_pos.mpr hv.ne'; omega
  rcases maxform_bound_large_n hK hn hsmall hq hv hcop h with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (cancel_aux hM (le_max_left _ _) hH h1)

/-- **Large heights, level `j`.**  Let `d = n(j+1) - (3j+6) ≥ 1`.  If `(3K)^d ≤ H^(n+3j+6)`,
then `M^d ≤ 3^(j+2)·H^(j+2)`: the threshold `K` has disappeared from the conclusion.  (For
`j = 0` the condition holds as soon as `H ≥ 3K`; see `eps_one_large_height`.) -/
theorem maxform_large_height {j K : ℕ} (hK : AbcMax j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    (hd : 3 * j + 6 < n * (j + 1)) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n)
    (hH : (3 * K) ^ (n * (j + 1) - (3 * j + 6)) ≤
      (max u.natAbs v.natAbs) ^ (n + 3 * j + 6)) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max u.natAbs v.natAbs) ^ (j + 2) := by
  rcases maxform_cancelled hK hK1 hn hq hv hcop h with h1 | h1
  · -- `(M^d)^n = (M^n)^d ≤ (3KH)^d ≤ H^(n+3j+6+d) = (H^(j+2))^n ≤ (3^(j+2) H^(j+2))^n`
    obtain ⟨d, hdd⟩ : ∃ d, d = n * (j + 1) - (3 * j + 6) := ⟨_, rfl⟩
    rw [← hdd] at hH ⊢
    obtain ⟨M, hMdef⟩ : ∃ M, M = max a.natAbs (max b.natAbs q.natAbs) := ⟨_, rfl⟩
    obtain ⟨H, hHdef⟩ : ∃ H, H = max u.natAbs v.natAbs := ⟨_, rfl⟩
    rw [← hMdef, ← hHdef] at h1 ⊢
    rw [← hHdef] at hH
    have hsum : n + 3 * j + 6 + d = n * (j + 2) := by
      rw [hdd]
      have : n * (j + 2) = n * (j + 1) + n := by ring
      omega
    have key : (M ^ d) ^ n ≤ (3 ^ (j + 2) * H ^ (j + 2)) ^ n := by
      calc (M ^ d) ^ n = (M ^ n) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (3 * K * H) ^ d := Nat.pow_le_pow_left h1 d
        _ = (3 * K) ^ d * H ^ d := by rw [mul_pow]
        _ ≤ H ^ (n + 3 * j + 6) * H ^ d := Nat.mul_le_mul_right _ hH
        _ = H ^ (n * (j + 2)) := by rw [← pow_add, hsum]
        _ = (H ^ (j + 2)) ^ n := by rw [← pow_mul, mul_comm]
        _ ≤ (3 ^ (j + 2) * H ^ (j + 2)) ^ n :=
            Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)) n
    exact (Nat.pow_le_pow_iff_left (by omega)).mp key
  · exact h1

/-! ### Level `j = 0` (exponent `1 + ε` with `ε = 1`) -/

/-- **ε = 1, `n ≥ 6`:** `M^n ≤ 3·K·H` or `M^(n-6) ≤ 9·H²`.  For `n ≥ 7` this is
`M ≤ max((3KH)^(1/n), (9H²)^(1/(n-6)))`, see `eps_one_real`. -/
theorem eps_one {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 6 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max u.natAbs v.natAbs) ^ 2 := by
  have e : n * (0 + 1) - (3 * 0 + 6) = n - 6 := by omega
  rcases maxform_cancelled (j := 0) hK hK1 (by omega) hq hv hcop h with h1 | h1
  · exact Or.inl h1
  · right
    rw [e] at h1
    calc _ ≤ 3 ^ (0 + 2) * (max u.natAbs v.natAbs) ^ (0 + 2) := h1
      _ = 9 * (max u.natAbs v.natAbs) ^ 2 := by norm_num

/-- **ε = 1, combined:** `M^(n-6) ≤ 9·max(H, 3K)²` for `n ≥ 6`.  Compare `nine_generic`
(revision 4): `M^(n-6) ≤ 9·K·H²`. -/
theorem eps_one_max {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 6 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
      9 * (max (max u.natAbs v.natAbs) (3 * K)) ^ 2 := by
  have hM : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'; omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = max a.natAbs (max b.natAbs q.natAbs) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = max u.natAbs v.natAbs := ⟨_, rfl⟩
  have hHle : H ≤ max H (3 * K) := le_max_left _ _
  have hKle : 3 * K ≤ max H (3 * K) := le_max_right _ _
  rcases eps_one hK hK1 hn hq hv hcop h with h1 | h1
  · rw [← hMdef, ← hHdef] at h1
    rw [← hMdef, ← hHdef]
    rw [← hMdef] at hM
    calc M ^ (n - 6) ≤ M ^ n := Nat.pow_le_pow_right hM (by omega)
      _ ≤ 3 * K * H := h1
      _ ≤ max H (3 * K) * max H (3 * K) := Nat.mul_le_mul hKle hHle
      _ = 1 * (max H (3 * K)) ^ 2 := by ring
      _ ≤ 9 * (max H (3 * K)) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  · rw [← hMdef, ← hHdef] at h1
    rw [← hMdef, ← hHdef]
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHle 2))

/-- **ε = 1, large heights:** if `H ≥ 3K` then `M^(n-6) ≤ 9·H²` (no tower constant). -/
theorem eps_one_large_height {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 6 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n)
    (hH : 3 * K ≤ max u.natAbs v.natAbs) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max u.natAbs v.natAbs) ^ 2 := by
  have h1 := eps_one_max hK hK1 hn hq hv hcop h
  rwa [max_eq_left hH] at h1

/-- **ε = 1, large exponents:** if `3K < 2^n` then `M^(n-6) ≤ 9·H²` (no tower constant). -/
theorem eps_one_large_n {K : ℕ} (hK : AbcMax 0 K) {n : ℕ} (hn : 6 ≤ n)
    (hsmall : 3 * K < 2 ^ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max u.natAbs v.natAbs) ^ 2 := by
  have hM : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'; omega
  have hH : 0 < max u.natAbs v.natAbs := by
    have := Int.natAbs_pos.mpr hv.ne'; omega
  have e : n * (0 + 1) - (3 * 0 + 6) = n - 6 := by omega
  rcases maxform_cancelled_large_n (j := 0) hK (by omega) hsmall hq hv hcop h with h1 | h1
  · calc (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6)
        ≤ (max a.natAbs (max b.natAbs q.natAbs)) ^ n := Nat.pow_le_pow_right hM (by omega)
      _ ≤ 4 * max u.natAbs v.natAbs := h1
      _ ≤ 9 * (max u.natAbs v.natAbs * max u.natAbs v.natAbs) :=
          Nat.mul_le_mul (by norm_num) (Nat.le_mul_of_pos_left _ hH)
      _ = 9 * (max u.natAbs v.natAbs) ^ 2 := by ring
  · rw [e] at h1
    calc _ ≤ 3 ^ (0 + 2) * (max u.natAbs v.natAbs) ^ (0 + 2) := h1
      _ = 9 * (max u.natAbs v.natAbs) ^ 2 := by norm_num

/-! ### Small exponents `n = 4, 5, 6` -/

/-- **`n = 6`** (level `j = 1`): `M^6 ≤ 3·K·H` or `M ≤ 3·H`. -/
theorem six_max {K : ℕ} (hK : AbcMax 1 K) (hK1 : 1 ≤ K)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ 6 + 3 * b ^ 6) = u * q ^ 6) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ 6 ≤ 3 * K * max u.natAbs v.natAbs ∨
    max a.natAbs (max b.natAbs q.natAbs) ≤ 3 * max u.natAbs v.natAbs := by
  rcases maxform_cancelled (j := 1) hK hK1 (by norm_num) hq hv hcop h with h1 | h1
  · exact Or.inl h1
  · right
    have h2 : (max a.natAbs (max b.natAbs q.natAbs)) ^ 3 ≤ (3 * max u.natAbs v.natAbs) ^ 3 := by
      calc (max a.natAbs (max b.natAbs q.natAbs)) ^ 3
          = (max a.natAbs (max b.natAbs q.natAbs)) ^ (6 * (1 + 1) - (3 * 1 + 6)) := by norm_num
        _ ≤ 3 ^ (1 + 2) * (max u.natAbs v.natAbs) ^ (1 + 2) := h1
        _ = (3 * max u.natAbs v.natAbs) ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2

/-- **`n = 5`** (level `j = 1`): `M^5 ≤ 3·K·H` or `M ≤ 27·H³`. -/
theorem five_max {K : ℕ} (hK : AbcMax 1 K) (hK1 : 1 ≤ K)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ 5 + 3 * b ^ 5) = u * q ^ 5) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ 5 ≤ 3 * K * max u.natAbs v.natAbs ∨
    max a.natAbs (max b.natAbs q.natAbs) ≤ 27 * (max u.natAbs v.natAbs) ^ 3 := by
  rcases maxform_cancelled (j := 1) hK hK1 (by norm_num) hq hv hcop h with h1 | h1
  · exact Or.inl h1
  · right
    calc max a.natAbs (max b.natAbs q.natAbs)
        = (max a.natAbs (max b.natAbs q.natAbs)) ^ (5 * (1 + 1) - (3 * 1 + 6)) := by norm_num
      _ ≤ 3 ^ (1 + 2) * (max u.natAbs v.natAbs) ^ (1 + 2) := h1
      _ = 27 * (max u.natAbs v.natAbs) ^ 3 := by norm_num

/-- **`n = 4`** (level `j = 3`): `M^4 ≤ 3·K·H` or `M ≤ 243·H⁵`. -/
theorem four_max {K : ℕ} (hK : AbcMax 3 K) (hK1 : 1 ≤ K)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ 4 + 3 * b ^ 4) = u * q ^ 4) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ 4 ≤ 3 * K * max u.natAbs v.natAbs ∨
    max a.natAbs (max b.natAbs q.natAbs) ≤ 243 * (max u.natAbs v.natAbs) ^ 5 := by
  rcases maxform_cancelled (j := 3) hK hK1 (by norm_num) hq hv hcop h with h1 | h1
  · exact Or.inl h1
  · right
    calc max a.natAbs (max b.natAbs q.natAbs)
        = (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * (3 + 1) - (3 * 3 + 6)) := by norm_num
      _ ≤ 3 ^ (3 + 2) * (max u.natAbs v.natAbs) ^ (3 + 2) := h1
      _ = 243 * (max u.natAbs v.natAbs) ^ 5 := by norm_num

/-! ### Rational forms (`H = H(z) = max(|num z|, den z)`) -/

/-- **Maximum form, cancelled, rational data** (threshold `K ≥ 1`, level `j`, `n ≥ 2`). -/
theorem maxform_cancelled_rat {j K : ℕ} (hK : AbcMax j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max z.num.natAbs z.den ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := maxform_cancelled hK hK1 hn hq hvpos hcop (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

/-- **ε = 1, rational data, `n ≥ 6`:** `M^n ≤ 3·K·H(z)` or `M^(n-6) ≤ 9·H(z)²`. -/
theorem eps_one_rat {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 6 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * K * max z.num.natAbs z.den ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max z.num.natAbs z.den) ^ 2 := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := eps_one hK hK1 hn hq hvpos hcop (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

/-- **ε = 1, large exponents, rational data:** if `3K < 2^n` (`n ≥ 6`) then
`M^(n-6) ≤ 9·H(z)²`. -/
theorem eps_one_large_n_rat {K : ℕ} (hK : AbcMax 0 K) {n : ℕ} (hn : 6 ≤ n)
    (hsmall : 3 * K < 2 ^ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max z.num.natAbs z.den) ^ 2 := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := eps_one_large_n hK hn hsmall hq hvpos hcop (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

/-! ### The candidate bound in real form -/

theorem le_rpow_inv_of_pow_le {M B k : ℕ} (hk : k ≠ 0) (h : M ^ k ≤ B) :
    (M : ℝ) ≤ (B : ℝ) ^ ((k : ℝ)⁻¹) := by
  have h1 : ((M : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = (M : ℝ) :=
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg M) hk
  have h2 : ((M : ℝ) ^ k) ≤ (B : ℝ) := by exact_mod_cast h
  calc (M : ℝ) = ((M : ℝ) ^ k) ^ ((k : ℝ)⁻¹) := h1.symm
    _ ≤ (B : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)

/-- **The candidate bound** (ε = 1, `n ≥ 7`, rational data):
`M ≤ max((3·K·H(z))^(1/n), (9·H(z)²)^(1/(n-6)))`. -/
theorem eps_one_real {K : ℕ} (hK : AbcMax 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 7 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ≤
      max (((3 * K * max z.num.natAbs z.den : ℕ) : ℝ) ^ ((n : ℝ)⁻¹))
        (((9 * (max z.num.natAbs z.den) ^ 2 : ℕ) : ℝ) ^ (((n - 6 : ℕ) : ℝ)⁻¹)) := by
  rcases eps_one_rat hK hK1 (by omega) x y z hxyz a b q hq hx hy hcop with h1 | h1
  · exact le_max_of_le_left (le_rpow_inv_of_pow_le (by omega) h1)
  · exact le_max_of_le_right (le_rpow_inv_of_pow_le (by omega) h1)

end Decode007
