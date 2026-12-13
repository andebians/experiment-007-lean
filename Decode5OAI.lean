/-
Experiment 007, revision 5: discharging the maximum-form hypothesis with the formal effective abc
result of the OpenAI repository `openai/math` (commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
file `lean/OAI/NumberTheory/ABC/Effective/Main.lean`, bundled under `OAI/` and checked by `verify_abc.py`).

The only upstream theorem used is

  `OAI.NumberTheory.ABC.Effective.log_radical_bound :
     ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
       (heightThreshold η : ℝ) ≤ Real.log c → (1 - η) * Real.log c < Real.log (radical (a * b * c))`

with the upstream definitions `radical`, `eta`, `wittLength`, `digitCount`, `heightThreshold` and
`cutoff` (file `lean/OAI/NumberTheory/ABC/Effective/Statement.lean`).  From it we prove
`AbcMax j (Kf j)` for every `j` (`abcMax_formal`), with the explicit threshold
`Kf j = cutoff (1/(j+1)) = 3 ^ heightThreshold (1/(j+3))`.  With it the theorems of `Decode5` and
the theorems of revision 4 that are stated for a generic constant hold without hypotheses
(their only axioms are Lean's standard ones, see `Audit5.lean`).

We also prove `Kf j ≤ tower 6 (10^15 (j+2))` (`Kf_le_tower`).  The right-hand side is the
threshold `tow_6(10^15 N)`, `N = 1 + ⌈1/ε⌉`, of Theorem A of the manuscript "The abc conjecture"
for `ε = 1/(j+1)`; so the formal theorem implies the inequality of Theorem A in maximum form for
these `ε` (`abcMax_theoremA`).  The formal threshold is far larger than the constant
`T_3(12 j + 90)` of the statement announced on 7 December 2026 (hypothesis A of revision 4), which
this comparison alone does not establish. The comparison `Kf j > tower 3 (12 j + 90)` is in `Kf_gt_announced`.

No `sorry`, no axioms of our own.
-/
import OAI.NumberTheory.ABC.Effective.Main
import Decode5

namespace Decode007.Formal

open Decode007 Decode007.Hyp OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

/-! ### Dictionary -/

/-- The two radicals agree definitionally. -/
theorem radical_eq_naturalRadical (n : ℕ) : radical n = naturalRadical n := rfl

/-- `eta (1/(j+1)) = 1/(j+3)`. -/
theorem eta_one_div (j : ℕ) : eta (1 / ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 3) := by
  unfold eta
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- The threshold of the formalisation at level `j`: `cutoff (1/(j+1))`. -/
noncomputable def Kf (j : ℕ) : ℕ := cutoff (1 / ((j : ℝ) + 1))

theorem Kf_eq (j : ℕ) : Kf j = 3 ^ heightThreshold (1 / ((j : ℝ) + 3)) := by
  unfold Kf cutoff
  rw [eta_one_div]

theorem one_le_Kf (j : ℕ) : 1 ≤ Kf j := by
  rw [Kf_eq]
  exact Nat.one_le_pow _ _ (by norm_num)

/-! ### The maximum form from `log_radical_bound` -/

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- `c^(j+2) < R^(j+3)` and `R ≥ 1` give `c^(j+1) ≤ R^(j+2)`, since `(j+3)(j+1) ≤ (j+2)²`. -/
theorem pow_step {c R j : ℕ} (hR : 1 ≤ R) (h : c ^ (j + 2) < R ^ (j + 3)) :
    c ^ (j + 1) ≤ R ^ (j + 2) := by
  have h1 : (c ^ (j + 1)) ^ (j + 2) < (R ^ (j + 2)) ^ (j + 2) := by
    calc (c ^ (j + 1)) ^ (j + 2) = (c ^ (j + 2)) ^ (j + 1) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (R ^ (j + 3)) ^ (j + 1) := Nat.pow_lt_pow_left h (by omega)
      _ = R ^ ((j + 3) * (j + 1)) := by rw [← pow_mul]
      _ ≤ R ^ ((j + 2) * (j + 2)) := Nat.pow_le_pow_right hR (by nlinarith)
      _ = (R ^ (j + 2)) ^ (j + 2) := by rw [← pow_mul]
  exact ((Nat.pow_lt_pow_iff_left (by omega)).mp h1).le

/-- **The maximum form at level `j`, from the formal effective abc theorem.**  For coprime positive
`a + b = c`: `c ≤ Kf j` or `c^(j+1) ≤ rad(abc)^(j+2)`. -/
theorem abcMax_formal (j : ℕ) : AbcMax j (Kf j) := by
  intro a b c ha hb hab hc
  rcases le_or_gt c (Kf j) with hle | hlt
  · exact Or.inl hle
  · right
    rw [Kf_eq] at hlt
    set η : ℝ := 1 / ((j : ℝ) + 3) with hηdef
    have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 / 2 := by
      rw [hηdef]
      apply one_div_lt_one_div_of_lt (by norm_num)
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hηj : η * ((j : ℝ) + 3) = 1 := by
      rw [hηdef]; field_simp
    have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hlog : (heightThreshold η : ℝ) ≤ Real.log c := by
      have h1 : ((3 ^ heightThreshold η : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hlt
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow] at h2
      have h3 : (0 : ℝ) ≤ (heightThreshold η : ℝ) := Nat.cast_nonneg _
      have h4 : 1 < Real.log ((3 : ℕ) : ℝ) := by rw [Nat.cast_ofNat]; exact one_lt_log_three
      nlinarith
    have key := log_radical_bound η hη0 hη1 a b c ha hb hc hab hlog
    rw [radical_eq_naturalRadical] at key
    obtain ⟨R, hRdef⟩ : ∃ R, R = naturalRadical (a * b * c) := ⟨_, rfl⟩
    rw [← hRdef] at key ⊢
    have hR1 : 1 ≤ R := by rw [hRdef]; exact naturalRadical_pos _
    have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    -- `(j+2) log c < (j+3) log R`
    have k2 : ((j : ℝ) + 2) * Real.log c < ((j : ℝ) + 3) * Real.log R := by
      have h := mul_lt_mul_of_pos_left key hj3
      have e : ((j : ℝ) + 3) * ((1 - η) * Real.log c) = ((j : ℝ) + 2) * Real.log c := by
        have e1 : ((j : ℝ) + 3) * ((1 - η) * Real.log c) =
            ((j : ℝ) + 3) * Real.log c - (η * ((j : ℝ) + 3)) * Real.log c := by ring
        rw [e1, hηj]; ring
      rw [e] at h
      exact h
    have k3 : (c : ℝ) ^ (j + 2) < (R : ℝ) ^ (j + 3) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      exact k2
    have k4 : c ^ (j + 2) < R ^ (j + 3) := by exact_mod_cast k3
    exact pow_step hR1 k4

/-- The multiplicative form `AbcPow j (Kf j)` (the hypothesis shape of revision 4). -/
theorem abcPow_formal (j : ℕ) : AbcPow j (Kf j) :=
  abcPow_of_abcMax (abcMax_formal j) (one_le_Kf j)

/-! ### Comparison with the thresholds of the manuscript and of the announced statement -/

theorem le_tower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_refl _
  | succ k ih =>
    rw [tower]
    exact ih.trans (Nat.lt_two_pow_self).le

theorem tower_succ_eq (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := by rw [tower]

/-- `⌈64000 / (1/(j+3))⌉₊ = 64000 (j+3)`. -/
theorem ceil_witt (j : ℕ) : ⌈(64000 : ℝ) / (1 / ((j : ℝ) + 3))⌉₊ = 64000 * (j + 3) := by
  have e : (64000 : ℝ) / (1 / ((j : ℝ) + 3)) = ((64000 * (j + 3) : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [e, Nat.ceil_natCast]

/-- The upstream threshold in closed form, for a generic value `w0` of the ceiling (kept as a
variable so that no large literal is ever unfolded). -/
theorem heightThreshold_of_ceil {η : ℝ} {w0 : ℕ} (h : ⌈(64000 : ℝ) / η⌉₊ = w0) :
    heightThreshold η = 2 ^ (2 ^ (3 * 2 ^ (50 * w0))) := by
  unfold heightThreshold digitCount wittLength
  rw [h, ← pow_mul 2 w0 50, ← pow_mul 2 (2 ^ (w0 * 50)) 3, mul_comm w0 50,
    mul_comm (2 ^ (50 * w0)) 3]

/-- `heightThreshold (1/(j+3)) = 2^(2^(3·2^(50·64000·(j+3))))`. -/
theorem heightThreshold_eq (j : ℕ) :
    heightThreshold (1 / ((j : ℝ) + 3)) = 2 ^ (2 ^ (3 * 2 ^ (50 * (64000 * (j + 3))))) :=
  heightThreshold_of_ceil (ceil_witt j)

/-- `tower h` is monotone. -/
theorem tower_mono (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => exact hxy
  | succ k ih =>
    rw [tower_succ_eq, tower_succ_eq]
    exact Nat.pow_le_pow_right (by norm_num) ih

theorem one_le_tower_succ (h x : ℕ) : 1 ≤ tower (h + 1) x := by
  rw [tower_succ_eq]
  exact Nat.one_le_two_pow

/-- The iterate of `x ↦ 2^x` used in hypothesis I is `tower`. -/
theorem iterate_eq_tower (h x : ℕ) : (fun x : ℕ => 2 ^ x)^[h] x = tower h x := by
  induction h generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, tower_succ_eq]

/-- **The formal threshold is at most the threshold of Theorem A** for `ε = 1/(j+1)`:
`Kf j ≤ tow_6(10^15 (j+2))`. -/
theorem Kf_le_tower (j : ℕ) : Kf j ≤ tower 6 (10 ^ 15 * (j + 2)) := by
  rw [Kf_eq, heightThreshold_eq]
  obtain ⟨w, hw⟩ : ∃ w, w = 50 * (64000 * (j + 3)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 10 ^ 15 * (j + 2) := ⟨_, rfl⟩
  rw [← hw, ← hN]
  -- `w + 2 ≤ N ≤ tower 2 N`
  have h1 : w + 2 ≤ tower 2 N := by
    have : w + 2 ≤ N := by rw [hw, hN]; omega
    exact this.trans (le_tower 2 N)
  -- `3·2^w + 1 ≤ 2^(w+2) ≤ tower 3 N`
  have h2 : 3 * 2 ^ w + 1 ≤ tower 3 N := by
    have e : 2 ^ (w + 2) = 4 * 2 ^ w := by rw [pow_add]; ring
    have h3 : 3 * 2 ^ w + 1 ≤ 2 ^ (w + 2) := by
      have := Nat.one_le_two_pow (n := w)
      omega
    rw [tower_succ_eq]
    exact h3.trans (Nat.pow_le_pow_right (by norm_num) h1)
  -- `2^(3·2^w) + 1 ≤ 2^(3·2^w + 1) ≤ tower 4 N`
  have h4 : 2 ^ (3 * 2 ^ w) + 1 ≤ tower 4 N := by
    have h5 : 2 ^ (3 * 2 ^ w) + 1 ≤ 2 ^ (3 * 2 ^ w + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := 3 * 2 ^ w)
      omega
    rw [tower_succ_eq]
    exact h5.trans (Nat.pow_le_pow_right (by norm_num) h2)
  -- `3^HT ≤ 4^HT = 2^(2·HT) = 2^(2^(2^(3·2^w)+1)) ≤ tower 6 N`
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (3 * 2 ^ w) := ⟨_, rfl⟩
  rw [← hX] at h4 ⊢
  have h6 : 2 * 2 ^ X ≤ tower 5 N := by
    have e : 2 * 2 ^ X = 2 ^ (X + 1) := by rw [pow_succ]; ring
    rw [e, tower_succ_eq]
    exact Nat.pow_le_pow_right (by norm_num) h4
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ X := ⟨_, rfl⟩
  rw [← hY] at h6 ⊢
  calc 3 ^ Y ≤ 4 ^ Y := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * Y) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ tower 5 N := Nat.pow_le_pow_right (by norm_num) h6
    _ = tower 6 N := (tower_succ_eq 5 N).symm

/-- **Theorem A of the manuscript, maximum form, `ε = 1/(j+1)`**, from the formal theorem:
`c ≤ tow_6(10^15 (j+2))` or `c^(j+1) ≤ rad(abc)^(j+2)`. -/
theorem abcMax_theoremA (j : ℕ) : AbcMax j (tower 6 (10 ^ 15 * (j + 2))) :=
  abcMax_mono (abcMax_formal j) (Kf_le_tower j)

/-- **The formal threshold exceeds the constant of the announced statement A**:
`tower 3 (12 j + 90) < Kf j`.  So the formal theorem does not give hypothesis A of revision 4. -/
theorem Kf_gt_announced (j : ℕ) : tower 3 (12 * j + 90) < Kf j := by
  rw [Kf_eq, heightThreshold_eq]
  obtain ⟨w, hw⟩ : ∃ w, w = 50 * (64000 * (j + 3)) := ⟨_, rfl⟩
  rw [← hw]
  -- `12 j + 90 < w`, so `tower 3 (12 j + 90) < 2^2^2^w ≤ 2^2^(3·2^w) < 3^2^2^(3·2^w)`
  have h0 : 12 * j + 90 < w := by rw [hw]; omega
  have h1 : tower 3 (12 * j + 90) < tower 3 w := by
    simp only [tower]
    apply Nat.pow_lt_pow_right (by norm_num)
    apply Nat.pow_lt_pow_right (by norm_num)
    exact Nat.pow_lt_pow_right (by norm_num) h0
  have h2 : tower 3 w ≤ 2 ^ 2 ^ (3 * 2 ^ w) := by
    simp only [tower]
    apply Nat.pow_le_pow_right (by norm_num)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ 2 ^ (3 * 2 ^ w) ≤ 3 ^ 2 ^ 2 ^ (3 * 2 ^ w) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by norm_num) _)
  exact lt_of_lt_of_le h1 (h2.trans h3)

/-! ### Unconditional consequences (only Lean's standard axioms) -/

/-- **ε = 1, unconditional** (`n ≥ 6`): `M^n ≤ 3·Kf 0·H` or `M^(n-6) ≤ 9·H²`. -/
theorem eps_one_formal {n : ℕ} (hn : 6 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * Kf 0 * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max u.natAbs v.natAbs) ^ 2 :=
  eps_one (abcMax_formal 0) (one_le_Kf 0) hn hq hv hcop h

/-- **ε = 1, unconditional, one inequality:** `M^(n-6) ≤ 9·max(H, 3·Kf 0)²` for `n ≥ 6`. -/
theorem eps_one_max_formal {n : ℕ} (hn : 6 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
      9 * (max (max u.natAbs v.natAbs) (3 * Kf 0)) ^ 2 :=
  eps_one_max (abcMax_formal 0) (one_le_Kf 0) hn hq hv hcop h

/-- **ε = 1, large heights, unconditional:** if `H ≥ 3·Kf 0` then `M^(n-6) ≤ 9·H²`. -/
theorem eps_one_large_height_formal {n : ℕ} (hn : 6 ≤ n) {a b q u v : ℤ} (hq : 0 < q)
    (hv : 0 < v) (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n)
    (hH : 3 * Kf 0 ≤ max u.natAbs v.natAbs) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max u.natAbs v.natAbs) ^ 2 :=
  eps_one_large_height (abcMax_formal 0) (one_le_Kf 0) hn hq hv hcop h hH

/-- **The candidate bound, unconditional** (ε = 1, `n ≥ 7`, rational data):
`M ≤ max((3·Kf 0·H(z))^(1/n), (9·H(z)²)^(1/(n-6)))`. -/
theorem eps_one_real_formal {n : ℕ} (hn : 7 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ≤
      max (((3 * Kf 0 * max z.num.natAbs z.den : ℕ) : ℝ) ^ ((n : ℝ)⁻¹))
        (((9 * (max z.num.natAbs z.den) ^ 2 : ℕ) : ℝ) ^ (((n - 6 : ℕ) : ℝ)⁻¹)) :=
  eps_one_real (abcMax_formal 0) (one_le_Kf 0) hn x y z hxyz a b q hq hx hy hcop

/-- Theorem A's threshold for `ε = 1/(j+1)` may be replaced by any larger tower argument. -/
theorem abcMax_theoremA_of_le {j N : ℕ} (hN : 10 ^ 15 * (j + 2) ≤ N) : AbcMax j (tower 6 N) :=
  abcMax_mono (abcMax_theoremA j) (tower_mono 6 hN)

/-- **The candidate bound with the threshold of Theorem A** (`K = tow_6(2·10^15)`),
unconditional. -/
theorem eps_one_real_theoremA {n : ℕ} (hn : 7 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    ((max a.natAbs (max b.natAbs q.natAbs) : ℕ) : ℝ) ≤
      max (((3 * tower 6 (10 ^ 15 * 2) * max z.num.natAbs z.den : ℕ) : ℝ) ^ ((n : ℝ)⁻¹))
        (((9 * (max z.num.natAbs z.den) ^ 2 : ℕ) : ℝ) ^ (((n - 6 : ℕ) : ℝ)⁻¹)) :=
  eps_one_real (abcMax_theoremA_of_le (j := 0) (N := 10 ^ 15 * 2) (by norm_num))
    (one_le_tower_succ 5 _) hn x y z hxyz a b q hq hx hy hcop

/-- **Level `j`, unconditional:** `M^n ≤ 3·Kf j·H` or `M^(n(j+1)-(3j+6)) ≤ 3^(j+2)·H^(j+2)`. -/
theorem maxform_cancelled_formal (j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * Kf j * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max u.natAbs v.natAbs) ^ (j + 2) :=
  maxform_cancelled (abcMax_formal j) (one_le_Kf j) hn hq hv hcop h

/-- **Level `j`, large exponents, unconditional** (`3·Kf j < 2^n`):
`M^n ≤ 4·H` or `M^(n(j+1)-(3j+6)) ≤ 3^(j+2)·H^(j+2)`. -/
theorem maxform_cancelled_large_n_formal (j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hsmall : 3 * Kf j < 2 ^ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 4 * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max u.natAbs v.natAbs) ^ (j + 2) :=
  maxform_cancelled_large_n (abcMax_formal j) hn hsmall hq hv hcop h

/-- **Level `j`, rational form, unconditional:** for `x = a/q`, `y = b/q` in lowest terms and
`z = x^n + 3y^n`, `M^n ≤ 3·Kf j·H(z)` or `M^(n(j+1)-(3j+6)) ≤ 3^(j+2)·H(z)^(j+2)`. -/
theorem maxform_cancelled_rat_formal (j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * Kf j * max z.num.natAbs z.den ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max z.num.natAbs z.den) ^ (j + 2) :=
  maxform_cancelled_rat (abcMax_formal j) (one_le_Kf j) hn x y z hxyz a b q hq hx hy hcop

/-- **Level `j`, large heights, unconditional:** with `d = n(j+1)-(3j+6) ≥ 1`, if
`(3·Kf j)^d ≤ H^(n+3j+6)` then `M^d ≤ 3^(j+2)·H^(j+2)`. -/
theorem maxform_large_height_formal (j : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hd : 3 * j + 6 < n * (j + 1)) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n)
    (hH : (3 * Kf j) ^ (n * (j + 1) - (3 * j + 6)) ≤
      (max u.natAbs v.natAbs) ^ (n + 3 * j + 6)) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1) - (3 * j + 6)) ≤
      3 ^ (j + 2) * (max u.natAbs v.natAbs) ^ (j + 2) :=
  maxform_large_height (abcMax_formal j) (one_le_Kf j) hn hd hq hv hcop h hH

/-- **ε = 1, large exponents, unconditional:** if `3·Kf 0 < 2^n` then `M^(n-6) ≤ 9·H(z)²`. -/
theorem eps_one_large_n_formal {n : ℕ} (hn : 6 ≤ n) (hsmall : 3 * Kf 0 < 2 ^ n)
    (x y z : ℚ) (hxyz : x ^ n + 3 * y ^ n = z) (a b q : ℤ) (hq : 0 < q)
    (hx : x = a / q) (hy : y = b / q) (hcop : Int.gcd (Int.gcd a b) q = 1) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * (max z.num.natAbs z.den) ^ 2 :=
  eps_one_large_n_rat (abcMax_formal 0) hn hsmall x y z hxyz a b q hq hx hy hcop

/-- **`n = 4, 5, 6`, unconditional.** -/
theorem six_formal {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ 6 + 3 * b ^ 6) = u * q ^ 6) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ 6 ≤ 3 * Kf 1 * max u.natAbs v.natAbs ∨
    max a.natAbs (max b.natAbs q.natAbs) ≤ 3 * max u.natAbs v.natAbs :=
  six_max (abcMax_formal 1) (one_le_Kf 1) hq hv hcop h

theorem five_formal {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ 5 + 3 * b ^ 5) = u * q ^ 5) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ 5 ≤ 3 * Kf 1 * max u.natAbs v.natAbs ∨
    max a.natAbs (max b.natAbs q.natAbs) ≤ 27 * (max u.natAbs v.natAbs) ^ 3 :=
  five_max (abcMax_formal 1) (one_le_Kf 1) hq hv hcop h

theorem four_formal {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ 4 + 3 * b ^ 4) = u * q ^ 4) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ 4 ≤ 3 * Kf 3 * max u.natAbs v.natAbs ∨
    max a.natAbs (max b.natAbs q.natAbs) ≤ 243 * (max u.natAbs v.natAbs) ^ 5 :=
  four_max (abcMax_formal 3) (one_le_Kf 3) hq hv hcop h

/-- **Revision 4's Corollary 1, unconditional with the formal constant:**
`M^(n-6) ≤ 9·Kf 0·H²` for `n ≥ 6`. -/
theorem nine_formal {n : ℕ} (hn : 6 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤ 9 * Kf 0 * (max u.natAbs v.natAbs) ^ 2 :=
  nine_generic (abcPow_formal 0) (one_le_Kf 0) hn hq hv hcop h

/-- **Revision 4's Corollary 2, unconditional with the formal constant:**
`M^(4n-15) ≤ 243·(Kf 3)⁴·H⁵` for `n ≥ 4`. -/
theorem ge_four_formal {n : ℕ} (hn : 4 ≤ n) {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v)
    (hcop : Int.gcd (Int.gcd a b) q = 1) (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (4 * n - 15) ≤
      243 * (Kf 3) ^ 4 * (max u.natAbs v.natAbs) ^ 5 :=
  four_generic (abcPow_formal 3) (one_le_Kf 3) hn hq hv hcop h

/-- **Image membership is a finite search, unconditional** (`n ≥ 7`). -/
theorem image_iff_box_formal {n : ℕ} (hn : 7 ≤ n) (z : ℚ) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ a ∈ Finset.Icc (-(maxBox (Kf 0) z : ℤ)) (maxBox (Kf 0) z),
    ∃ b ∈ Finset.Icc (-(maxBox (Kf 0) z : ℤ)) (maxBox (Kf 0) z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (maxBox (Kf 0) z),
      ((max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * Kf 0 * max z.num.natAbs z.den ∨
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (n - 6) ≤
          9 * (max z.num.natAbs z.den) ^ 2) ∧
      ((a : ℚ) / q) ^ n + 3 * ((b : ℚ) / q) ^ n = z :=
  image_iff_maxBox (abcMax_formal 0) (one_le_Kf 0) hn z

/-- **Bounded-height uniqueness, unconditional** (level `0`): for odd `n` with `3·Kf 0 < 2^n` and
`n ≥ 2L + 10`, two preimages of a `z` with `H(z) < 2^L` coincide. -/
theorem preimage_unique_formal {n L : ℕ} (hodd : Odd n) (hsmall : 3 * Kf 0 < 2 ^ n)
    (hn : 2 * L + 10 ≤ n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) (x y x' y' : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' :=
  preimage_unique_explicit (abcMax_formal 0) hodd hsmall hn z hL x y x' y' h h'

/-- **Bounded-height uniqueness, unconditional, level `j`:** for odd `n` with `3·Kf j < 2^n` and
`(L + 5)(j + 2) ≤ n (j + 1)`, two preimages of a `z` with `H(z) < 2^L` coincide. -/
theorem preimage_unique_formal_j (j : ℕ) {n L : ℕ} (hodd : Odd n) (hsmall : 3 * Kf j < 2 ^ n)
    (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L)
    (x y x' y' : ℚ) (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) :
    x = x' ∧ y = y' :=
  preimage_unique_explicit_j (abcMax_formal j) hodd hsmall hn z hL x y x' y' h h'

/-- **Bounded-height image, unconditional, odd `n`:** for `3·Kf 0 < 2^n` and `n ≥ 2L + 10`, a `z`
with `H(z) < 2^L` is a value iff `z ∈ {-4, …, 4}`. -/
theorem image_odd_formal {n L : ℕ} (hodd : Odd n) (hsmall : 3 * Kf 0 < 2 ^ n)
    (hn : 2 * L + 10 ≤ n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m :=
  image_odd_explicit (abcMax_formal 0) hodd hsmall hn z hL

/-- **Bounded-height image, unconditional, even `n`:** the value set is `{0, 1, 3, 4}`. -/
theorem image_even_formal {n L : ℕ} (heven : Even n) (hsmall : 3 * Kf 0 < 2 ^ n)
    (hn : 2 * L + 10 ≤ n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) :=
  image_even_explicit (abcMax_formal 0) heven hsmall hn z hL

/-- **Bounded-height location, unconditional, level `j`:** for `3·Kf j < 2^n` and
`(L + 5)(j + 2) ≤ n (j + 1)`, every preimage of a `z` with `H(z) < 2^L` lies in `{-1,0,1}²`. -/
theorem small_preimage_formal_j (j : ℕ) {n L : ℕ} (hsmall : 3 * Kf j < 2 ^ n)
    (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (x y z : ℚ) (h : x ^ n + 3 * y ^ n = z)
    (hL : max z.num.natAbs z.den < 2 ^ L) :
    ∃ s t : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ x = s ∧ y = t :=
  small_preimage_explicit_j (abcMax_formal j) hsmall hn x y z h hL

/-- **Bounded-height image, unconditional, level `j`, odd `n`:** the value set is
`{-4, …, 4}`. -/
theorem image_odd_formal_j (j : ℕ) {n L : ℕ} (hodd : Odd n) (hsmall : 3 * Kf j < 2 ^ n)
    (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ z = m :=
  image_odd_explicit_j (abcMax_formal j) hodd hsmall hn z hL

/-- **Bounded-height image, unconditional, level `j`, even `n`:** the value set is
`{0, 1, 3, 4}`. -/
theorem image_even_formal_j (j : ℕ) {n L : ℕ} (heven : Even n) (hsmall : 3 * Kf j < 2 ^ n)
    (hn : (L + 5) * (j + 2) ≤ n * (j + 1)) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔ (z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4) :=
  image_even_explicit_j (abcMax_formal j) heven hsmall hn z hL

/-- **Main case `a, b, u ≠ 0`, unconditional, level `j`:** the separate bounds for the
numerator and the denominator in the first branch, or the second branch. -/
theorem maxform_main_case_formal (j : ℕ) {n : ℕ} (hn : 1 ≤ n) {a b q u v : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : 0 < q) (hu : u ≠ 0)
    (hcop : Nat.gcd (Nat.gcd a.natAbs b.natAbs) q.natAbs = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    ((a.natAbs ^ n ≤ 3 * Kf j * u.natAbs ∧ b.natAbs ^ n ≤ Kf j * u.natAbs ∧
        q.natAbs ^ n ≤ 3 * Kf j * v.natAbs) ∧
      (3 * Kf j < 2 ^ n → a.natAbs ^ n ≤ u.natAbs ∧ b.natAbs ^ n ≤ u.natAbs ∧
        q.natAbs ^ n ≤ 4 * v.natAbs)) ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) :=
  maxform_main_case (abcMax_formal j) hn ha hb hq hu hcop h

/-- **Maximum form, all cases, unconditional, level `j`:** `M^n ≤ 3·Kf j·H`, or
`M^(n(j+1)) ≤ 3^(j+2)·|u|·H^(j+1)·M^(3j+6)`. -/
theorem maxform_bound_formal (j : ℕ) {n : ℕ} (hn : 2 ≤ n) {a b q u v : ℤ} (hq : 0 < q)
    (hv : 0 < v) (hcop : Int.gcd (Int.gcd a b) q = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 3 * Kf j * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) :=
  maxform_bound (abcMax_formal j) (one_le_Kf j) hn hq hv hcop h

/-- **Maximum form for large exponents, unconditional, level `j`** (`3·Kf j < 2^n`):
`M^n ≤ 4·H`, or `M^(n(j+1)) ≤ 3^(j+2)·|u|·H^(j+1)·M^(3j+6)`. -/
theorem maxform_bound_large_n_formal (j : ℕ) {n : ℕ} (hn : 2 ≤ n) (hsmall : 3 * Kf j < 2 ^ n)
    {a b q u v : ℤ} (hq : 0 < q) (hv : 0 < v) (hcop : Int.gcd (Int.gcd a b) q = 1)
    (h : v * (a ^ n + 3 * b ^ n) = u * q ^ n) :
    (max a.natAbs (max b.natAbs q.natAbs)) ^ n ≤ 4 * max u.natAbs v.natAbs ∨
    (max a.natAbs (max b.natAbs q.natAbs)) ^ (n * (j + 1)) ≤
      3 ^ (j + 2) * (u.natAbs * (max u.natAbs v.natAbs) ^ (j + 1)) *
        (max a.natAbs (max b.natAbs q.natAbs)) ^ (3 * j + 6) :=
  maxform_bound_large_n (abcMax_formal j) hn hsmall hq hv hcop h

/-- For every `m ≥ 24` and `n ≥ tower 6 m`: `3·Kf 0 < 2^n` (the argument `m` is kept as a
variable, so that no large literal is ever evaluated). -/
theorem small_of_tower {m n : ℕ} (hm : 24 ≤ m) (hN : tower 6 m ≤ n) : 3 * Kf 0 < 2 ^ n := by
  rw [Kf_eq, heightThreshold_eq]
  obtain ⟨w, hw⟩ : ∃ w, w = 50 * (64000 * (0 + 3)) := ⟨_, rfl⟩
  rw [← hw]
  have hw' : w + 2 ≤ tower 2 m := by
    have h0 : w + 2 ≤ 2 ^ 24 := by rw [hw]; norm_num
    have h1 : 2 ^ 24 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h2 : 2 ^ m ≤ tower 2 m := by
      rw [tower_succ_eq]
      exact Nat.pow_le_pow_right (by norm_num) (le_tower 1 m)
    exact h0.trans (h1.trans h2)
  have h3 : 3 * 2 ^ w + 1 ≤ tower 3 m := by
    have h3a : 3 * 2 ^ w + 1 ≤ 2 ^ (w + 2) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := w); omega
    rw [tower_succ_eq]
    exact h3a.trans (Nat.pow_le_pow_right (by norm_num) hw')
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (3 * 2 ^ w) := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by
    rw [hX]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 * 2 ^ w) := Nat.pow_le_pow_right (by norm_num)
          (by have := Nat.one_le_two_pow (n := w); omega)
  have h4 : X + 2 ≤ tower 4 m := by
    have h4a : X + 2 ≤ 2 ^ (3 * 2 ^ w + 1) := by
      rw [pow_succ, ← hX]; omega
    rw [tower_succ_eq]
    exact h4a.trans (Nat.pow_le_pow_right (by norm_num) h3)
  rw [← hX]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ X := ⟨_, rfl⟩
  rw [← hY]
  have h5 : 2 * Y + 2 < tower 6 m := by
    have h5a : 2 * Y + 2 ≤ 2 ^ (X + 2) := by
      rw [pow_add, ← hY]
      have : 1 ≤ Y := by rw [hY]; exact Nat.one_le_two_pow
      omega
    have h5b : 2 ^ (X + 2) ≤ tower 5 m := by
      rw [tower_succ_eq]; exact Nat.pow_le_pow_right (by norm_num) h4
    rw [tower_succ_eq]
    exact lt_of_le_of_lt (h5a.trans h5b) Nat.lt_two_pow_self
  calc 3 * 3 ^ Y < 4 * 4 ^ Y :=
        Nat.mul_lt_mul_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)
          (by positivity)
    _ = 2 ^ (2 * Y + 2) := by rw [pow_add, pow_mul]; norm_num; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.le.trans hN)

/-- In the range of hypothesis I the condition `3·Kf 0 < 2^n` holds automatically:
`T_6(421) ≤ n` implies `3·Kf 0 < 2^n`. -/
theorem small_of_threshold {n : ℕ} (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) :
    3 * Kf 0 < 2 ^ n :=
  small_of_tower (m := 421) (by norm_num) (by rw [← iterate_eq_tower]; exact hN)

/-- **Hypothesis I is needed only at large heights.**  For odd `n ≥ T_6(421)` (the range of
hypothesis I) two rational pairs with the same value `z`, `H(z) < 2^L`, `2L + 10 ≤ n`, coincide;
no hypothesis is used. -/
theorem injective_low_height_formal {n L : ℕ} (hodd : Odd n)
    (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) (hn : 2 * L + 10 ≤ n) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) (x y x' y' : ℚ)
    (h : x ^ n + 3 * y ^ n = z) (h' : x' ^ n + 3 * y' ^ n = z) : x = x' ∧ y = y' :=
  preimage_unique_formal hodd (small_of_threshold hN) hn z hL x y x' y' h h'

/-- **Decoding under hypothesis I alone** (revision 4 needed A and I): for odd `n ≥ T_6(421)`,
`z` is a value iff the finite box contains a triple `(a, b, q)` with `(a/q)^n + 3 (b/q)^n = z`, and
then `(a/q, b/q)` is the only preimage. -/
theorem decode_formal (hI : HypI) {n : ℕ} (hodd : Odd n)
    (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n) (z : ℚ) :
    (∃ x y : ℚ, x ^ n + 3 * y ^ n = z) ↔
    ∃ a ∈ Finset.Icc (-(maxBox (Kf 0) z : ℤ)) (maxBox (Kf 0) z),
    ∃ b ∈ Finset.Icc (-(maxBox (Kf 0) z : ℤ)) (maxBox (Kf 0) z),
    ∃ q ∈ Finset.Icc (1 : ℤ) (maxBox (Kf 0) z),
      ((a : ℚ) / q) ^ n + 3 * ((b : ℚ) / q) ^ n = z ∧
      ∀ x y : ℚ, x ^ n + 3 * y ^ n = z → x = a / q ∧ y = b / q := by
  constructor
  · intro hex
    obtain ⟨a, ha, b, hb, q, hq, -, hz⟩ :=
      (image_iff_box_formal (seven_le_of_threshold hN) z).mp hex
    exact ⟨a, ha, b, hb, q, hq, hz, fun x y hxy => preimage_unique hI hodd hN hxy hz⟩
  · rintro ⟨a, -, b, -, q, -, h, -⟩
    exact ⟨a / q, b / q, h⟩

/-- **Verified executable decoder, unconditional** (tail range): for odd `n` with
`3·Kf 0 < 2^n` and `2 L + 10 ≤ n`, and `H(z) < 2^L`, the preimages of `z` are exactly the answer of
the computable function `tailDecode`. -/
theorem tailDecode_formal {n L : ℕ} (hodd : Odd n) (hsmall : 3 * Kf 0 < 2 ^ n)
    (hn : 2 * L + 10 ≤ n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) (x y : ℚ) :
    x ^ n + 3 * y ^ n = z ↔ tailDecode z = some (x, y) :=
  tailDecode_spec (abcMax_formal 0) hodd hsmall hn z hL x y

/-- **The same in the range of hypothesis I**, without any hypothesis: for odd `n ≥ T_6(421)` and
`2 L + 10 ≤ n`, the preimages of a `z` with `H(z) < 2^L` are exactly the answer of `tailDecode`. -/
theorem tailDecode_threshold {n L : ℕ} (hodd : Odd n) (hN : (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n)
    (hn : 2 * L + 10 ≤ n) (z : ℚ) (hL : max z.num.natAbs z.den < 2 ^ L) (x y : ℚ) :
    x ^ n + 3 * y ^ n = z ↔ tailDecode z = some (x, y) :=
  tailDecode_formal hodd (small_of_threshold hN) hn z hL x y

end Decode007.Formal
