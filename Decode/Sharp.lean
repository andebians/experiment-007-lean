/-
Experiment 007, revision 2: the sharpened height bound for `x^n + 3 y^n = z` over ℚ.

Everything is derived from the announced abc statement `AbcInequalityRationals.Statement`, which
is used ONLY as an explicit hypothesis (never as an axiom).  No `sorry`.

For every level `j` (abc exponent `1 + 1/(j+1)`, constant `K_j = tower 3 (12 j + 90)`) the main
result is the natural-number inequality

  M^(n (j+1)) ≤ 3^(j+2) · K_j^(j+1) · |u| · max(|u|,v)^(j+1) · M^(3j+6)        (u ≠ 0, n ≥ 2)

which is the (j+1)-st power of `M^n ≤ 3^(1+ε) K_j |u|^ε max(|u|,v) M^(3+3ε)`, `ε = 1/(j+1)`.
-/
import Decode.Height

namespace Decode007

open AbcInequalityRationals.AbcStatement

/-! ### abc at level `j`, in natural-number form -/

/-- abc at level `j` with constant `K`, raised to the power `j + 1` so that no real exponent
occurs: `c^(j+1) ≤ K^(j+1) · rad(abc)^(j+2)`. -/
def AbcPow (j K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ^ (j + 1) ≤ K ^ (j + 1) * naturalRadical (a * b * c) ^ (j + 2)

/-- The announced statement gives `AbcPow j (tower 3 (12 j + 90))` for every `j`. -/
theorem abcPow_of_statement (hA : AbcInequalityRationals.Statement) (j : ℕ) :
    AbcPow j (tower 3 (12 * j + 90)) := by
  intro a b c ha hb hab hsum
  have h0 := hA j a b c ha hb hab hsum
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hR0 : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hexp : (1 + 1 / ((j : ℝ) + 1)) * ((j + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, one_mul, div_mul_cancel₀ _ hj]
    ring
  have h2 : ((naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((j : ℝ) + 1))) ^ (j + 1) =
      (naturalRadical (a * b * c) : ℝ) ^ (j + 2) := by
    rw [← Real.rpow_natCast _ (j + 1), ← Real.rpow_mul hR0, hexp, Real.rpow_natCast]
  have h1 := pow_le_pow_left₀ hc0 h0 (j + 1)
  rw [mul_pow, h2] at h1
  exact_mod_cast h1

theorem one_le_tower3 (x : ℕ) : 1 ≤ tower 3 x := one_le_tower_succ 2 x

/-- `AbcPow` for three positive naturals that form a sum in some order. -/
theorem abcPow_max {j K : ℕ} (hK : AbcPow j K) (x y z : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hxy : Nat.Coprime x y) (h : x + y = z ∨ y + z = x ∨ x + z = y) :
    (max x (max y z)) ^ (j + 1) ≤ K ^ (j + 1) * naturalRadical (x * y * z) ^ (j + 2) := by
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

/-! ### Elementary divisibilities -/

theorem prodA (A1 B1 U1 Q n : ℕ) (hn : 1 ≤ n) :
    A1 ^ n * (3 * B1 ^ n) * (U1 * Q ^ n) ∣ (3 * (A1 * B1 * U1 * Q)) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨3 ^ k * U1 ^ k, by ring⟩

theorem prodB (A1 B1 U1 Q n : ℕ) (hn : 1 ≤ n) :
    A1 ^ n * B1 ^ n * (U1 * Q ^ n) ∣ (A1 * B1 * U1 * Q) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨U1 ^ k, by ring⟩

/-! ### The arithmetic core, in natural numbers

`a = a1·e`, `b = b1·e` with `e = gcd(a,b)`; `u = e^n·u1`; `w = a1^n + 3 b1^n`, `v·w = u1·q^n`;
`g = gcd(a1^n, 3 b1^n) ∈ {1,3}`; `(x,y,z) = (a1^n, 3 b1^n, w)/g` is the coprime triple. -/

theorem sharp_nat_core {j K n e A B A1 B1 Q U U1 V W x y z g : ℕ}
    (hn : 1 ≤ n) (he : 0 < e) (hA1 : 0 < A1) (hB1 : 0 < B1) (hQ : 0 < Q) (hU1 : 0 < U1)
    (hA : A = A1 * e) (hB : B = B1 * e) (hU : U = e ^ n * U1)
    (hVW : V * W = U1 * Q ^ n)
    (hXn : A1 ^ n = x * g) (hYn : 3 * B1 ^ n = y * g) (hZn : W = z * g)
    (hg : g = 1 ∨ g = 3)
    (habc : (max x (max y z)) ^ (j + 1) ≤ K ^ (j + 1) * naturalRadical (x * y * z) ^ (j + 2)) :
    (max A (max B Q)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (U * (max U V) ^ (j + 1)) * (max A (max B Q)) ^ (3 * j + 6) := by
  have hn0 : n ≠ 0 := by omega
  have hgpos : 0 < g := by rcases hg with rfl | rfl <;> norm_num
  have hP : A1 * B1 * U1 * Q ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA1 hB1) hU1) hQ).ne'
  have hWdvd : W ∣ U1 * Q ^ n := Dvd.intro_left V hVW
  -- (i) the radical step: g · rad(xyz) ≤ 3 · a1 b1 u1 q
  have hgR : g * naturalRadical (x * y * z) ≤ 3 * (A1 * B1 * U1 * Q) := by
    rcases hg with rfl | rfl
    · have hx : x ∣ A1 ^ n := ⟨1, hXn⟩
      have hy : y ∣ 3 * B1 ^ n := ⟨1, hYn⟩
      have hz : z ∣ U1 * Q ^ n := (Dvd.intro 1 hZn.symm).trans hWdvd
      have hdv : x * y * z ∣ (3 * (A1 * B1 * U1 * Q)) ^ n :=
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx hy) hz).trans (prodA A1 B1 U1 Q n hn)
      have h3P : 3 * (A1 * B1 * U1 * Q) ≠ 0 := by omega
      have := naturalRadical_le_of_dvd_pow h3P hn0 hdv
      omega
    · have hx : x ∣ A1 ^ n := ⟨3, hXn⟩
      have hy : y ∣ B1 ^ n := ⟨1, by omega⟩
      have hz : z ∣ U1 * Q ^ n := (Dvd.intro 3 hZn.symm).trans hWdvd
      have hdv : x * y * z ∣ (A1 * B1 * U1 * Q) ^ n :=
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx hy) hz).trans (prodB A1 B1 U1 Q n hn)
      have := naturalRadical_le_of_dvd_pow hP hn0 hdv
      omega
  -- (ii) sizes, with T = e^n · g · max(x,y,z)
  obtain ⟨m, hm⟩ : ∃ m, m = max x (max y z) := ⟨_, rfl⟩
  rw [← hm] at habc
  have hxm : x ≤ m := by omega
  have hym : y ≤ m := by omega
  have hzm : z ≤ m := by omega
  obtain ⟨T, hT⟩ : ∃ T, T = e ^ n * g * m := ⟨_, rfl⟩
  have hTA : A ^ n ≤ T := by
    rw [hA, mul_pow, hXn, hT]
    calc x * g * e ^ n = e ^ n * g * x := by ring
      _ ≤ e ^ n * g * m := Nat.mul_le_mul_left _ hxm
  have hTB : B ^ n ≤ T := by
    rw [hB, mul_pow, hT]
    calc B1 ^ n * e ^ n ≤ 3 * (B1 ^ n * e ^ n) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = e ^ n * (3 * B1 ^ n) := by ring
      _ = e ^ n * g * y := by rw [hYn]; ring
      _ ≤ e ^ n * g * m := Nat.mul_le_mul_left _ hym
  have hTQ : U * Q ^ n ≤ V * T := by
    rw [hU, hT]
    calc e ^ n * U1 * Q ^ n = e ^ n * (U1 * Q ^ n) := by ring
      _ = e ^ n * (V * W) := by rw [hVW]
      _ = V * (e ^ n * g * z) := by rw [hZn]; ring
      _ ≤ V * (e ^ n * g * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hzm)
  -- (iii) abc bounds T
  obtain ⟨R, hR⟩ : ∃ R, R = naturalRadical (x * y * z) := ⟨_, rfl⟩
  rw [← hR] at habc hgR
  have hTpow : T ^ (j + 1) ≤ 3 ^ (j + 2) * K ^ (j + 1) * (A * B * U * Q) ^ (j + 2) := by
    have h1 : T ^ (j + 1) = (e ^ n) ^ (j + 1) * g ^ (j + 1) * m ^ (j + 1) := by
      rw [hT, mul_pow, mul_pow]
    have h2 : g ^ (j + 1) * R ^ (j + 2) ≤ (3 * (A1 * B1 * U1 * Q)) ^ (j + 2) := by
      calc g ^ (j + 1) * R ^ (j + 2) ≤ g ^ (j + 2) * R ^ (j + 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hgpos (by omega))
        _ = (g * R) ^ (j + 2) := by rw [mul_pow]
        _ ≤ (3 * (A1 * B1 * U1 * Q)) ^ (j + 2) := Nat.pow_le_pow_left hgR _
    have h3 : (e ^ n) ^ (j + 1) ≤ (e ^ (n + 2)) ^ (j + 2) := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right he (Nat.mul_le_mul (by omega) (by omega))
    have h4 : A * B * U * Q = e ^ (n + 2) * (A1 * B1 * U1 * Q) := by
      rw [hA, hB, hU]; ring
    calc T ^ (j + 1) = (e ^ n) ^ (j + 1) * g ^ (j + 1) * m ^ (j + 1) := h1
      _ ≤ (e ^ n) ^ (j + 1) * g ^ (j + 1) * (K ^ (j + 1) * R ^ (j + 2)) :=
          Nat.mul_le_mul_left _ habc
      _ = (e ^ n) ^ (j + 1) * K ^ (j + 1) * (g ^ (j + 1) * R ^ (j + 2)) := by ring
      _ ≤ (e ^ (n + 2)) ^ (j + 2) * K ^ (j + 1) * (3 * (A1 * B1 * U1 * Q)) ^ (j + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) h2
      _ = 3 ^ (j + 2) * K ^ (j + 1) * (A * B * U * Q) ^ (j + 2) := by rw [h4]; ring
  -- (iv) assembly
  obtain ⟨M, hM⟩ : ∃ M, M = max A (max B Q) := ⟨_, rfl⟩
  obtain ⟨Hh, hH⟩ : ∃ Hh, Hh = max U V := ⟨_, rfl⟩
  rw [← hM, ← hH]
  have hAM : A ≤ M := by omega
  have hBM : B ≤ M := by omega
  have hQM : Q ≤ M := by omega
  have hUH : U ≤ Hh := by omega
  have hVH : V ≤ Hh := by omega
  have hUpos : 0 < U := by rw [hU]; exact Nat.mul_pos (pow_pos he n) hU1
  have hN : (A * B * U * Q) ^ (j + 2) ≤ U ^ (j + 2) * M ^ (3 * j + 6) := by
    have h5 : A * B * U * Q ≤ U * M ^ 3 := by
      calc A * B * U * Q = U * (A * B * Q) := by ring
        _ ≤ U * (M * M * M) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hAM hBM) hQM)
        _ = U * M ^ 3 := by ring
    calc (A * B * U * Q) ^ (j + 2) ≤ (U * M ^ 3) ^ (j + 2) := Nat.pow_le_pow_left h5 _
      _ = U ^ (j + 2) * M ^ (3 * j + 6) := by ring
  have hTfinal : T ^ (j + 1) ≤ 3 ^ (j + 2) * K ^ (j + 1) * (U ^ (j + 2) * M ^ (3 * j + 6)) :=
    hTpow.trans (Nat.mul_le_mul_left _ hN)
  have hUU : U ^ (j + 2) ≤ U * Hh ^ (j + 1) := by
    calc U ^ (j + 2) = U * U ^ (j + 1) := by ring
      _ ≤ U * Hh ^ (j + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUH _)
  have hUV : U * V ^ (j + 1) ≤ U * Hh ^ (j + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hVH _)
  have hside : ∀ t : ℕ, t ^ n ≤ T → t ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (U * Hh ^ (j + 1)) * M ^ (3 * j + 6) := by
    intro t ht
    calc t ^ (n * (j + 1)) = (t ^ n) ^ (j + 1) := pow_mul t n (j + 1)
      _ ≤ T ^ (j + 1) := Nat.pow_le_pow_left ht _
      _ ≤ 3 ^ (j + 2) * K ^ (j + 1) * (U ^ (j + 2) * M ^ (3 * j + 6)) := hTfinal
      _ ≤ 3 ^ (j + 2) * K ^ (j + 1) * (U * Hh ^ (j + 1) * M ^ (3 * j + 6)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hUU)
      _ = 3 ^ (j + 2) * K ^ (j + 1) * (U * Hh ^ (j + 1)) * M ^ (3 * j + 6) := by ring
  rcases (by omega : M = A ∨ M = B ∨ M = Q) with e1 | e1 | e1
  · have h5 := hside A hTA
    rwa [← e1] at h5
  · have h5 := hside B hTB
    rwa [← e1] at h5
  · have h6 : (U * Q ^ n) ^ (j + 1) ≤ (V * T) ^ (j + 1) := Nat.pow_le_pow_left hTQ _
    have h7 : U ^ (j + 1) * Q ^ (n * (j + 1)) ≤
        U ^ (j + 1) * (3 ^ (j + 2) * K ^ (j + 1) * (U * Hh ^ (j + 1)) * M ^ (3 * j + 6)) := by
      calc U ^ (j + 1) * Q ^ (n * (j + 1)) = (U * Q ^ n) ^ (j + 1) := by ring
        _ ≤ (V * T) ^ (j + 1) := h6
        _ = V ^ (j + 1) * T ^ (j + 1) := mul_pow V T (j + 1)
        _ ≤ V ^ (j + 1) * (3 ^ (j + 2) * K ^ (j + 1) * (U ^ (j + 2) * M ^ (3 * j + 6))) :=
            Nat.mul_le_mul_left _ hTfinal
        _ = U ^ (j + 1) * (3 ^ (j + 2) * K ^ (j + 1) * (U * V ^ (j + 1)) * M ^ (3 * j + 6)) := by
            ring
        _ ≤ U ^ (j + 1) * (3 ^ (j + 2) * K ^ (j + 1) * (U * Hh ^ (j + 1)) * M ^ (3 * j + 6)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hUV))
    have h8 := Nat.le_of_mul_le_mul_left h7 (pow_pos hUpos (j + 1))
    rwa [← e1] at h8

/-! ### From integers to the core -/

/-- Main case (`a, b, u ≠ 0`) of the sharpened bound, for a generic abc constant at level `j`.
Neither `0 < v` nor coprimality of `u, v` is needed here. -/
theorem sharp_main_case {j K : ℕ} (hK : AbcPow j K) {n : ℕ} (hn : 1 ≤ n) {a b q u v : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : 0 < q) (hu : u ≠ 0)
    (hcop : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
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
  have hU : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  have hcopn : Nat.Coprime (e ^ n) (q.natAbs ^ n) := Nat.Coprime.pow n n heQ
  have hdvdU : e ^ n ∣ u.natAbs :=
    hcopn.dvd_of_dvd_mul_right
      ⟨v.natAbs * (a1 ^ n + 3 * b1 ^ n).natAbs, by rw [← hwn]; ring⟩
  obtain ⟨U1, hU1⟩ := hdvdU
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
  have habc := abcPow_max hK X'.natAbs Y'.natAbs (X' + Y').natAbs (Int.natAbs_pos.mpr hX')
    (Int.natAbs_pos.mpr hY') (Int.natAbs_pos.mpr hZ') hxy hor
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
  exact sharp_nat_core (j := j) (K := K) hn hepos (Int.natAbs_pos.mpr ha1)
    (Int.natAbs_pos.mpr hb1) hQ hU1pos hA hB hU1 hVW hXn hYn hZn hg13 habc

/-! ### Degenerate cases -/

/-- If `a = 0` or `b = 0` then `M^n ≤ 3 H` (no abc needed). -/
theorem degenerate_Mn {n : ℕ} (hn0 : n ≠ 0) {a b q u v : ℤ} (hv : 0 < v)
    (hcop' : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) (hab : a = 0 ∨ b = 0) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * max u.natAbs v.natAbs := by
  have hV : 0 < v.natAbs := Int.natAbs_pos.mpr hv.ne'
  rcases hab with ha | hb
  · subst ha
    have hWQ : Nat.Coprime b.natAbs q.natAbs := by simpa using hcop'
    have he : v.natAbs * (3 * b.natAbs ^ n) = u.natAbs * q.natAbs ^ n := by
      have h' : v * (3 * b ^ n) = u * q ^ n := by rw [← h, zero_pow hn0]; ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h'
    obtain ⟨d1, d2⟩ := degenerate hn0 (by norm_num) (by norm_num) hV hWQ he
    rcases (by simp; omega : max (0 : ℤ).natAbs (max b.natAbs q.natAbs) = b.natAbs ∨
        max (0 : ℤ).natAbs (max b.natAbs q.natAbs) = q.natAbs) with e | e
    · rw [e]; omega
    · rw [e]; exact d2
  · subst hb
    have hWQ : Nat.Coprime a.natAbs q.natAbs := by simpa using hcop'
    have he : v.natAbs * (1 * a.natAbs ^ n) = u.natAbs * q.natAbs ^ n := by
      have h' : v * a ^ n = u * q ^ n := by rw [← h, zero_pow hn0]; ring
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h'
    obtain ⟨d1, d2⟩ := degenerate hn0 (by norm_num) (by norm_num) hV hWQ he
    rcases (by simp; omega : max a.natAbs (max (0 : ℤ).natAbs q.natAbs) = a.natAbs ∨
        max a.natAbs (max (0 : ℤ).natAbs q.natAbs) = q.natAbs) with e | e
    · rw [e]; omega
    · rw [e]; exact d2

theorem deg_finish {j K n M H U : ℕ} (hK1 : 1 ≤ K) (hU : 1 ≤ U) (hM : 1 ≤ M)
    (hd : M ^ n ≤ 3 * H) :
    M ^ (n * (j + 1)) ≤ 3 ^ (j + 2) * K ^ (j + 1) * (U * H ^ (j + 1)) * M ^ (3 * j + 6) := by
  have h1 : 3 ^ (j + 1) ≤ 3 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 1 ≤ K ^ (j + 1) := Nat.one_le_pow _ _ hK1
  have h3 : 1 ≤ M ^ (3 * j + 6) := Nat.one_le_pow _ _ hM
  have h4 : H ^ (j + 1) ≤ U * H ^ (j + 1) := Nat.le_mul_of_pos_left _ hU
  calc M ^ (n * (j + 1)) = (M ^ n) ^ (j + 1) := pow_mul M n (j + 1)
    _ ≤ (3 * H) ^ (j + 1) := Nat.pow_le_pow_left hd _
    _ = 3 ^ (j + 1) * 1 * H ^ (j + 1) * 1 := by ring
    _ ≤ 3 ^ (j + 2) * K ^ (j + 1) * (U * H ^ (j + 1)) * M ^ (3 * j + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h4) h3

/-! ### The sharpened bound for a generic abc constant -/

/-- **Sharp form, `u ≠ 0`** (generic constant at level `j`). -/
theorem sharp_bound_ne_zero {j K : ℕ} (hK : AbcPow j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v) (hu : u ≠ 0)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  have hcop' : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1 := hcop
  have hn0 : n ≠ 0 := by omega
  have hU : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu
  have hM1 : 1 ≤ max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'
    omega
  by_cases hab : a = 0 ∨ b = 0
  · exact deg_finish hK1 hU hM1 (degenerate_Mn hn0 hv hcop' h hab)
  · have hab' := not_or.mp hab
    exact sharp_main_case hK (by omega) hab'.1 hab'.2 hq hu hcop' h

/-- **Uniform form, all `u`** (generic constant at level `j`). -/
theorem sharp_bound_all {j K : ℕ} (hK : AbcPow j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (max u.natAbs v.natAbs) ^ (j + 2) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  have hcop' : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1 := hcop
  have hn0 : n ≠ 0 := by omega
  have hM1 : 1 ≤ max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'
    omega
  have hH1 : 1 ≤ max u.natAbs v.natAbs := by
    have := Int.natAbs_pos.mpr hv.ne'
    omega
  by_cases hu : u = 0
  · -- then a = 0 or b = 0 by the 3-adic step
    have hab : a = 0 ∨ b = 0 := by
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
    have h5 := deg_finish (j := j) (U := max u.natAbs v.natAbs) hK1 hH1 hM1
      (degenerate_Mn hn0 hv hcop' h hab)
    calc (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1))
        ≤ 3 ^ (j + 2) * K ^ (j + 1) *
            (max u.natAbs v.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
            (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := h5
      _ = 3 ^ (j + 2) * K ^ (j + 1) * (max u.natAbs v.natAbs) ^ (j + 2) *
            (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by ring
  · have h5 := sharp_bound_ne_zero hK hK1 hn hq hv hu hcop h
    have h6 : u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1) ≤ (max u.natAbs v.natAbs) ^ (j + 2) := by
      calc u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)
          ≤ max u.natAbs v.natAbs * (max u.natAbs v.natAbs) ^ (j + 1) :=
            Nat.mul_le_mul_right _ (le_max_left _ _)
        _ = (max u.natAbs v.natAbs) ^ (j + 2) := by ring
    exact h5.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6))

/-- Corollary `j = 0`, generic constant: `M^(n-6) ≤ 9 K H²` for `n ≥ 6`. -/
theorem nine_generic {K : ℕ} (hK : AbcPow 0 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 6 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * K * (max u.natAbs v.natAbs) ^ 2 := by
  have hM1 : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'
    omega
  have h5 := sharp_bound_all hK hK1 (by omega : 2 ≤ n) hq hv hcop h
  have h6 : (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) *
      (max a.natAbs (max b.natAbs q.natAbs)) ^ 6 ≤
      (9 * K * (max u.natAbs v.natAbs) ^ 2) * (max a.natAbs (max b.natAbs q.natAbs)) ^ 6 := by
    calc (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) *
          (max a.natAbs (max b.natAbs q.natAbs)) ^ 6
        = (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (0 + 1)) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ (0 + 2) * K ^ (0 + 1) * (max u.natAbs v.natAbs) ^ (0 + 2) *
            (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * 0 + 6) := h5
      _ = (9 * K * (max u.natAbs v.natAbs) ^ 2) *
            (max a.natAbs (max b.natAbs q.natAbs)) ^ 6 := by ring
  exact Nat.le_of_mul_le_mul_right h6 (pow_pos hM1 6)

/-- Corollary `j = 3`, generic constant: `M^(4n-15) ≤ 243 K⁴ H⁵` for `n ≥ 4`. -/
theorem four_generic {K : ℕ} (hK : AbcPow 3 K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 4 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) ≤
      243 * K ^ 4 * (max u.natAbs v.natAbs) ^ 5 := by
  have hM1 : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'
    omega
  have h5 := sharp_bound_all hK hK1 (by omega : 2 ≤ n) hq hv hcop h
  have h6 : (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) *
      (max a.natAbs (max b.natAbs q.natAbs)) ^ 15 ≤
      (243 * K ^ 4 * (max u.natAbs v.natAbs) ^ 5) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ 15 := by
    calc (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) *
          (max a.natAbs (max b.natAbs q.natAbs)) ^ 15
        = (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (3 + 1)) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ (3 + 2) * K ^ (3 + 1) * (max u.natAbs v.natAbs) ^ (3 + 2) *
            (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * 3 + 6) := h5
      _ = (243 * K ^ 4 * (max u.natAbs v.natAbs) ^ 5) *
            (max a.natAbs (max b.natAbs q.natAbs)) ^ 15 := by ring
  exact Nat.le_of_mul_le_mul_right h6 (pow_pos hM1 15)

/-! ### Main theorems from the announced statement A (integer form) -/

/-- **Sharpened bound, general level `j`, `u ≠ 0`.**
`M^(n(j+1)) ≤ 3^(j+2) K_j^(j+1) |u| max(|u|,v)^(j+1) M^(3j+6)` with `K_j = tower 3 (12j+90)`. -/
theorem sharp_height_bound (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v) (hu : u ≠ 0)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (tower 3 (12 * j + 90)) ^ (j + 1) *
        (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) :=
  sharp_bound_ne_zero (abcPow_of_statement hA j) (one_le_tower3 _) hn hq hv hu hcop h

/-- **Sharpened bound, general level `j`, all `u`** (`H^(j+2)` in place of `|u| H^(j+1)`). -/
theorem sharp_height_bound_all (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (tower 3 (12 * j + 90)) ^ (j + 1) * (max u.natAbs v.natAbs) ^ (j + 2) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) :=
  sharp_bound_all (abcPow_of_statement hA j) (one_le_tower3 _) hn hq hv hcop h

/-- **Corollary 1 (integer form): `M^(n-6) ≤ 9 · T_3(90) · H²` for every `n ≥ 6`.** -/
theorem height_bound_nine (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
      9 * tower 3 90 * (max u.natAbs v.natAbs) ^ 2 := by
  have hK : AbcPow 0 (tower 3 90) := abcPow_of_statement hA 0
  exact nine_generic hK (one_le_tower3 90) hn hq hv hcop h

/-- **Corollary 2 (integer form): `M^(4n-15) ≤ 243 · T_3(126)⁴ · H⁵` for every `n ≥ 4`.** -/
theorem height_bound_ge_four (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 4 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) ≤
      243 * (tower 3 126) ^ 4 * (max u.natAbs v.natAbs) ^ 5 := by
  have hK : AbcPow 3 (tower 3 126) := abcPow_of_statement hA 3
  exact four_generic hK (one_le_tower3 126) hn hq hv hcop h

/-! ### Rational forms -/

/-- Clearing denominators: `x = a/q`, `y = b/q`, `x^n + 3 y^n = z` give the integer equation. -/
theorem rat_equation {n : ℕ} (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ)
    (hq : 0 < q) (hx : x = a / q) (hy : y = b / q) :
    (z.den : ℤ) * (a ^ n + 3 * b ^ n) = z.num * q ^ n := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqn : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n hq'
  have hden : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  have e1 : (a : ℚ) ^ n = x ^ n * (q : ℚ) ^ n := by rw [hx, div_pow, div_mul_cancel₀ _ hqn]
  have e2 : (b : ℚ) ^ n = y ^ n * (q : ℚ) ^ n := by rw [hy, div_pow, div_mul_cancel₀ _ hqn]
  have e3 : (z.num : ℚ) = z * (z.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den z)
  have key : ((z.den : ℤ) : ℚ) * ((a : ℚ) ^ n + 3 * (b : ℚ) ^ n) =
      (z.num : ℚ) * (q : ℚ) ^ n := by
    rw [e1, e2, e3]
    push_cast
    rw [← hxyz]
    ring
  exact_mod_cast key

/-- **Sharpened bound, rational form, general level `j`, `z ≠ 0`.** -/
theorem sharp_height_bound_rat (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (hz : z ≠ 0) (a b q : ℤ)
    (hq : 0 < q) (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (tower 3 (12 * j + 90)) ^ (j + 1) *
        (z.num.natAbs * (max z.num.natAbs z.den) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hu : z.num ≠ 0 := Rat.num_ne_zero.mpr hz
  have hfin := sharp_height_bound hA j hn hq hvpos hu hcop (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

/-- **Sharpened bound, rational form, general level `j`, all `z`.** -/
theorem sharp_height_bound_all_rat (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ)
    (hq : 0 < q) (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (tower 3 (12 * j + 90)) ^ (j + 1) * (max z.num.natAbs z.den) ^ (j + 2) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := sharp_height_bound_all hA j hn hq hvpos hcop
    (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

/-- **Corollary 1 (rational form): `M^(n-6) ≤ 9 · T_3(90) · H(z)²` for every `n ≥ 6`.** -/
theorem height_bound_nine_rat (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 6 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
      9 * tower 3 90 * (max z.num.natAbs z.den) ^ 2 := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := height_bound_nine hA hn hq hvpos hcop (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

/-- **Corollary 2 (rational form): `M^(4n-15) ≤ 243 · T_3(126)⁴ · H(z)⁵` for every `n ≥ 4`.** -/
theorem height_bound_ge_four_rat (hA : AbcInequalityRationals.Statement) {n : ℕ} (hn : 4 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) ≤
      243 * (tower 3 126) ^ 4 * (max z.num.natAbs z.den) ^ 5 := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := height_bound_ge_four hA hn hq hvpos hcop (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin


/-! ### The cancelled uniform form, general level `j`

`M^(n(j+1) - (3j+6)) ≤ 3^(j+2) K_j^(j+1) H^(j+2)`.  The subtraction is truncated subtraction of
natural numbers: when `n (j+1) ≤ 3j + 6` the left-hand side is `1` and the statement is trivial.
The exponent is positive exactly when `(n-3)(j+1) ≥ 4`, i.e. for `n ≥ 7` and every `j`, for
`n = 5, 6` and `j ≥ 1`, and for `n = 4` and `j ≥ 3`.  The corollaries `height_bound_nine`
(`j = 0`) and `height_bound_ge_four` (`j = 3`) are instances. -/

theorem sharp_bound_cancelled {j K : ℕ} (hK : AbcPow j K) (hK1 : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * K ^ (j + 1) * (max u.natAbs v.natAbs) ^ (j + 2) := by
  have hM1 : 0 < max a.natAbs (max b.natAbs q.natAbs) := by
    have := Int.natAbs_pos.mpr hq.ne'
    omega
  have hH1 : 0 < max u.natAbs v.natAbs := by
    have := Int.natAbs_pos.mpr hv.ne'
    omega
  have h5 := sharp_bound_all hK hK1 hn hq hv hcop h
  by_cases hle : 3 * j + 6 ≤ n * (j + 1)
  · have h6 : (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) ≤
        (3 ^ (j + 2) * K ^ (j + 1) * (max u.natAbs v.natAbs) ^ (j + 2)) *
          (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
      exact h5
    exact Nat.le_of_mul_le_mul_right h6 (pow_pos hM1 _)
  · have h0 : n * (j + 1) - (3 * j + 6) = 0 := by omega
    rw [h0, pow_zero]
    have hK0 : 0 < K := hK1
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hK0 _)) (pow_pos hH1 _)

/-- **Sharpened bound, cancelled uniform form, general level `j`** (integer data):
`M^(n(j+1) - (3j+6)) ≤ 3^(j+2) · T_3(12j+90)^(j+1) · H^(j+2)` (truncated subtraction). -/
theorem sharp_height_bound_cancelled (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (tower 3 (12 * j + 90)) ^ (j + 1) * (max u.natAbs v.natAbs) ^ (j + 2) :=
  sharp_bound_cancelled (abcPow_of_statement hA j) (one_le_tower3 _) hn hq hv hcop h

/-- **Sharpened bound, cancelled uniform form, general level `j`** (rational data). -/
theorem sharp_height_bound_cancelled_rat (hA : AbcInequalityRationals.Statement) (j : ℕ) {n : ℕ}
    (hn : 2 ≤ n) (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ)
    (hq : 0 < q) (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (tower 3 (12 * j + 90)) ^ (j + 1) * (max z.num.natAbs z.den) ^ (j + 2) := by
  have hvpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast z.den_pos
  have hfin := sharp_height_bound_cancelled hA j hn hq hvpos hcop
    (rat_equation x y z hxyz a b q hq hx hy)
  rw [Int.natAbs_natCast] at hfin
  exact hfin

end Decode007
