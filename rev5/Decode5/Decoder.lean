/-
Experiment 007, revision 5: an executable decoder for the tail range.

`tailDecode` is an ordinary computable function `ℚ → Option (ℚ × ℚ)` (nine comparisons).  For odd
`n` it is always sound (`tailDecode_sound`).  Under the maximum-form hypothesis `AbcMax 0 K` it is
also complete in the range `3 K < 2^n`, `2 L + 10 ≤ n`, `H(z) < 2^L` (`tailDecode_spec`): there the
set of preimages of `z` is exactly the answer of the decoder (empty for `none`).  The library
`Decode5OAI` removes the hypothesis.  The range of `n` is of tower size, so this decoder does not
replace the finite search of `image_iff_maxBox` for exponents that can actually be written down.
-/
import Decode5.Tail

namespace Decode007

open Decode007.Hyp

/-- The decoder of the tail range: the balanced-ternary digits of `z ∈ {-4, …, 4}`. -/
def tailDecode (z : ℚ) : Option (ℚ × ℚ) :=
  if z = 0 then some (0, 0)
  else if z = 1 then some (1, 0)
  else if z = -1 then some (-1, 0)
  else if z = 2 then some (-1, 1)
  else if z = -2 then some (1, -1)
  else if z = 3 then some (0, 1)
  else if z = -3 then some (0, -1)
  else if z = 4 then some (1, 1)
  else if z = -4 then some (-1, -1)
  else none

/-- **Soundness** for every odd `n`: an answer of the decoder is a preimage. -/
theorem tailDecode_sound {n : ℕ} (hodd : Odd n) {z x y : ℚ} (h : tailDecode z = some (x, y)) :
    x ^ n + 3 * y ^ n = z := by
  have hn : n ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  have hm : (-1 : ℚ) ^ n = -1 := hodd.neg_one_pow
  unfold tailDecode at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 h8
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst_vars
    simp only [hm, one_pow, zero_pow hn]
    norm_num

/-- **Completeness** in the tail range, under `AbcMax 0 K`. -/
theorem tailDecode_complete {K : ℕ} (hK : AbcMax 0 K) {n L : ℕ} (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (hn : 2 * L + 10 ≤ n) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) (x y : ℚ) (h : x ^ n + 3 * y ^ n = z) :
    tailDecode z = some (x, y) := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  have hm : (-1 : ℚ) ^ n = -1 := hodd.neg_one_pow
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := small_preimage_explicit hK hsmall hn x y z h hL
  subst h
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, hm, one_pow, zero_pow hn0] <;>
    norm_num [tailDecode]

/-- **The decoder is exact in the tail range** (under `AbcMax 0 K`): for odd `n` with `3 K < 2^n`
and `2 L + 10 ≤ n`, and `H(z) < 2^L`, a pair is a preimage of `z` iff it is the decoder's answer. -/
theorem tailDecode_spec {K : ℕ} (hK : AbcMax 0 K) {n L : ℕ} (hodd : Odd n)
    (hsmall : 3 * K < 2 ^ n) (hn : 2 * L + 10 ≤ n) (z : ℚ)
    (hL : max z.num.natAbs z.den < 2 ^ L) (x y : ℚ) :
    x ^ n + 3 * y ^ n = z ↔ tailDecode z = some (x, y) :=
  ⟨tailDecode_complete hK hodd hsmall hn z hL x y, tailDecode_sound hodd⟩

end Decode007
