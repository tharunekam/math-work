import Certificate
import DigitMass

namespace OMA.A093811Tail
open Finset

private theorem digitP_weight (k n : ℕ) (h : n < 10^k) : digitP k n = weight n := by
  unfold weight
  induction k generalizing n with
  | zero =>
    have z : n = 0 := by simpa using h
    simp [z, digitP]
  | succ k ih =>
    by_cases z : n = 0
    · simp [z, digitP]
    · rw [digitP, if_neg z, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) z, List.prod_cons]
      rw [ih (n/10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using h))]

private theorem decimal_digit (q d : ℕ) (hq : 0 < q) (hd : d < 10) :
    weight (q*10+d) = d * weight q := by
  unfold weight
  rw [Nat.add_comm, Nat.mul_comm q 10, Nat.digits_add 10 (by decide) d q hd
    (Or.inr (ne_of_gt hq)), List.prod_cons]

private theorem digit_mass_partial (q r : ℕ) (hr : r ≤ 10) :
    (∑ d ∈ range r, weight (q*10+d)) =
      digitSum r * weight q + if q = 0 ∧ 0 < r then 1 else 0 := by
  by_cases hq : q = 0
  · subst q
    have table : ∀ j : Fin 11,
        (∑ d ∈ range j.val, weight (0*10+d)) =
          digitSum j.val * weight 0 + if 0 = 0 ∧ 0 < j.val then 1 else 0 := by decide +kernel
    exact table ⟨r, by omega⟩
  · have pos : 0 < q := Nat.pos_of_ne_zero hq
    simp only [hq, false_and, if_false, Nat.add_zero]
    induction r with
    | zero => simp [digitSum]
    | succ r ih =>
      rw [sum_range_succ, ih (by omega), digitSum, Nat.add_mul, decimal_digit q r pos (by omega)]

private theorem digit_mass_tens (q : ℕ) :
    (∑ n ∈ range (q*10), weight n) =
        45 * (∑ h ∈ range q, weight h) + if q = 0 then 0 else 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, digit_mass_partial q 10 (by decide), sum_range_succ, Nat.mul_add]
    have digits : digitSum 10 = 45 := rfl
    rw [digits]
    by_cases hq : q = 0 <;> simp [hq] <;> omega

private theorem digit_mass_step (n : ℕ) (hn : n ≠ 0) :
    (∑ v ∈ range n, weight v) =
      1 + 45 * (∑ h ∈ range (n/10), weight h) + digitSum (n%10) * weight (n/10) := by
  let q := n/10
  let r := n%10
  have repr : q*10+r = n := by
    dsimp [q,r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n 10
  have rem : r < 10 := Nat.mod_lt _ (by decide)
  calc
    _ = ∑ v ∈ range (q*10+r), weight v := by rw [repr]
    _ = _ := by
      change (∑ v ∈ range (q*10+r), weight v) =
        1 + 45 * (∑ h ∈ range q, weight h) + digitSum r * weight q
      rw [sum_range_add, digit_mass_tens, digit_mass_partial q r (by omega)]
      by_cases hq : q = 0
      · have hpos : 0 < r := by omega
        simp [hq, hpos, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      · simp [hq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem prefixMass_spec (k n : ℕ) (h : n < 10^k) :
    prefixMass k n = ∑ v ∈ range n, weight v := by
  induction k generalizing n with
  | zero =>
    have z : n = 0 := by simpa using h
    simp [z, prefixMass]
  | succ k ih =>
    by_cases z : n = 0
    · simp [z, prefixMass]
    · have hq : n/10 < 10^k :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using h)
      rw [prefixMass, if_neg z, ih _ hq, digitP_weight _ _ hq, ← digit_mass_step n z]

private theorem headRows_Icc (lo hi : ℕ) (bound : hi < 100000) :
    headRows lo (hi+1-lo) = ∑ h ∈ Icc lo hi, weight h := by
  by_cases h : lo ≤ hi
  · have lo_limit : lo < 10^6 := by omega
    have end_limit : lo + (hi+1-lo) < 10^6 := by omega
    rw [headRows, prefixMass_spec _ _ end_limit, prefixMass_spec _ _ lo_limit,
      sum_range_add, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  · have len : hi+1-lo = 0 := by omega
    rw [len, headRows, Nat.add_zero, Nat.sub_self, Icc_eq_empty_of_lt (by omega), sum_empty]

theorem weightedHeads_spec (y c l u : ℕ) (hlu : l < u) (hend : headHi y c l < 100000) :
    weightedHeads y c l u =
      9^(3-c) * ∑ h ∈ Icc (headLo y c u) (headHi y c l), weight h := by
  rw [weightedHeads, if_pos hlu, headRows_Icc _ _ hend]

end OMA.A093811Tail
