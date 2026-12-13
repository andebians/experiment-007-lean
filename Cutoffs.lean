import Decode5OAI

/- Sufficient cutoffs for the two cases of the least-threshold remark.
   All height and decoder results in Decode5OAI retain their original parameters. -/
namespace Decode007.Formal
open Decode007.Hyp OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

theorem abcMax_of_eta (j : ℕ) (η : ℝ) (h0 : 0 < η) (hu : η < 1 / 2)
    (hj : η * ((j : ℝ) + 2) ≤ 1) :
    AbcMax j (3 ^ heightThreshold η) := by
  intro a b c ha hb hab hc
  rcases le_or_gt c (3 ^ heightThreshold η) with h | h
  · exact Or.inl h
  right
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : (0 : ℝ) < c := by linarith
  have hlog : (heightThreshold η : ℝ) ≤ Real.log c := by
    have hh : ((3 ^ heightThreshold η : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast h
    have ht := Real.log_lt_log (by positivity) hh
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at ht
    have hn : (0 : ℝ) ≤ heightThreshold η := Nat.cast_nonneg _
    nlinarith [one_lt_log_three]
  have key := log_radical_bound η h0 hu a b c ha hb hc hab hlog
  rw [radical_eq_naturalRadical] at key
  set R := naturalRadical (a * b * c)
  have hR : (0 : ℝ) < R := by exact_mod_cast (naturalRadical_pos (a * b * c))
  have bound : ((j : ℝ) + 1) * Real.log c < ((j : ℝ) + 2) * Real.log R := by
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left key (show (0 : ℝ) < j + 2 by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.log_nonneg hc1)
  have hp : (c : ℝ) ^ (j + 1) < (R : ℝ) ^ (j + 2) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    exact bound
  exact_mod_cast hp.le

theorem abcMax_next (j : ℕ) : AbcMax (j + 1) (Kf j) := by
  rw [Kf_eq]
  apply abcMax_of_eta _ _ (by positivity)
  · apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · push_cast
    have h : (j : ℝ) + 3 ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    ring

theorem abcMax_zero_two_fifths : AbcMax 0 (3 ^ heightThreshold (2 / 5)) := by
  apply abcMax_of_eta <;> norm_num

theorem cutoff_lt_of_ceil_lt {η θ : ℝ}
    (h : ⌈(64000 : ℝ) / η⌉₊ < ⌈(64000 : ℝ) / θ⌉₊) :
    (3 : ℕ) ^ heightThreshold η < 3 ^ heightThreshold θ := by
  unfold heightThreshold digitCount wittLength
  apply Nat.pow_lt_pow_right (by norm_num)
  apply Nat.pow_lt_pow_right (by norm_num)
  apply Nat.pow_lt_pow_left _ (by norm_num)
  apply Nat.pow_lt_pow_right (by norm_num)
  apply Nat.pow_lt_pow_left _ (by norm_num)
  exact Nat.pow_lt_pow_right (by norm_num) h

theorem Kf_lt_next (j : ℕ) : Kf j < Kf (j + 1) := by
  rw [Kf_eq, Kf_eq]
  apply cutoff_lt_of_ceil_lt
  rw [ceil_witt, ceil_witt]
  omega

theorem two_fifths_lt_Kf_zero : (3 : ℕ) ^ heightThreshold (2 / 5) < Kf 0 := by
  rw [Kf_eq]
  apply cutoff_lt_of_ceil_lt
  have e : (64000 : ℝ) / (2 / 5) = ((160000 : ℕ) : ℝ) := by norm_num
  rw [ceil_witt, e, Nat.ceil_natCast]
  norm_num

end Decode007.Formal

#print axioms Decode007.Formal.abcMax_next
#print axioms Decode007.Formal.abcMax_zero_two_fifths
#check Decode007.Formal.abcMax_next
#check Decode007.Formal.abcMax_zero_two_fifths
#print axioms Decode007.Formal.abcMax_of_eta
#print axioms Decode007.Formal.cutoff_lt_of_ceil_lt
#print axioms Decode007.Formal.Kf_lt_next
#print axioms Decode007.Formal.two_fifths_lt_Kf_zero
