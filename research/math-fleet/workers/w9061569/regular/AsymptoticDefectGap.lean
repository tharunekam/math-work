import Mathlib

open scoped BigOperators

namespace Erdos552

theorem asymptotic_opposite_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B E : ι → ι → ℤ) (x i j : ι)
    (hbin : ∀ k, B x k = 0 ∨ B x k = 1)
    (hxi : B x i = 1) (hij : E i j ≠ 0)
    (hzero : (∑ k, B x k * E k j) = 0) :
    ∃ k, B x k = 1 ∧ E k j * E i j < 0 := by
  classical
  by_contra hn
  have hnn (k : ι) : 0 ≤ B x k * E k j * E i j := by
    rcases hbin k with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [h, one_mul]
      exact le_of_not_gt (fun hk => hn ⟨k,h,hk⟩)
  have hp : 0 < B x i * E i j * E i j := by
    rw [hxi, one_mul]
    rcases lt_or_gt_of_ne hij with h | h
    · exact mul_pos_of_neg_of_neg h h
    · exact mul_pos h h
  have hs : (∑ k, B x k * E k j * E i j) = 0 := by
    rw [← Finset.sum_mul, hzero, zero_mul]
  have hsingle : B x i * E i j * E i j ≤ ∑ k, B x k * E k j * E i j :=
    Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
  rw [hs] at hsingle
  exact (not_le_of_gt hp) hsingle

theorem asymptotic_opposite_capacity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B E : ι → ι → ℤ) (i : ι) (X T : Finset ι)
    (hbin : ∀ x k, B x k = 0 ∨ B x k = 1)
    (hx : ∀ x ∈ X, B x i = 1)
    (hw : ∀ x ∈ X, ∃ k ∈ T, B x k = 1)
    (hcross : ∀ k ∈ T, (∑ x, B x i * B x k) = 1 + E i k) :
    (X.card : ℤ) ≤ (T.card : ℤ) + ∑ k, max (E i k) 0 := by
  classical
  have hB0 (x k : ι) : 0 ≤ B x k := by
    rcases hbin x k with h | h <;> omega
  have hp (x : ι) (hxx : x ∈ X) :
      (1 : ℤ) ≤ ∑ k ∈ T, B x i * B x k := by
    obtain ⟨k,hkt,hk⟩ := hw x hxx
    have hsingle : B x i * B x k ≤ ∑ l ∈ T, B x i * B x l :=
      Finset.single_le_sum (fun l _ => mul_nonneg (hB0 x i) (hB0 x l)) hkt
    calc
      (1 : ℤ) = B x i * B x k := by rw [hx x hxx, hk, one_mul]
      _ ≤ ∑ l ∈ T, B x i * B x l := hsingle
  calc
    (X.card : ℤ) = ∑ x ∈ X, (1 : ℤ) := by simp
    _ ≤ ∑ x ∈ X, ∑ k ∈ T, B x i * B x k :=
      Finset.sum_le_sum (fun x hxx => hp x hxx)
    _ = ∑ k ∈ T, ∑ x ∈ X, B x i * B x k := Finset.sum_comm
    _ ≤ ∑ k ∈ T, ∑ x, B x i * B x k := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
        (fun x _ _ => mul_nonneg (hB0 x i) (hB0 x k))
    _ = ∑ k ∈ T, (1 + E i k) := by
      apply Finset.sum_congr rfl
      exact hcross
    _ ≤ ∑ k ∈ T, (1 + max (E i k) 0) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := le_max_left (E i k) (0 : ℤ)
      omega
    _ = (T.card : ℤ) + ∑ k ∈ T, max (E i k) 0 := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ (T.card : ℤ) + ∑ k, max (E i k) 0 := by
      have hh : (∑ k ∈ T, max (E i k) 0) ≤ ∑ k, max (E i k) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          (fun k _ _ => le_max_right _ _)
      omega

theorem asymptotic_clean_bad_count (d m p a b t : ℤ)
    (hd : 0 < d) (ht : 0 < t) (hm : d ≤ m) (hmp : m ≤ p)
    (hp : p < 4*d) (hceil : d ≤ t^2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcounta : a*(4*t)^2 ≤ m*(m-d))
    (hcountb : b*(4*t+1) ≤ p) :
    4*(a+b) ≤ 3*d+4*t := by
  have hmd : 0 ≤ m-d := by omega
  have hm4 : 0 ≤ 4*d-m := by omega
  have hd3 : 0 ≤ 3*d-(m-d) := by omega
  have hbudget : m*(m-d) ≤ 12*d^2 := by
    nlinarith [mul_nonneg hm4 hmd, mul_nonneg (show 0 ≤ 4*d by omega) hd3]
  have hca : 4*a ≤ 3*d := by
    by_contra h
    have hpos : 0 < 4*a-3*d := by omega
    nlinarith [mul_pos hd hpos, mul_nonneg ha (show 0 ≤ t^2-d by linarith)]
  have hcb : b ≤ t := by
    by_contra h
    have hpos : 0 < b-t := by omega
    nlinarith [mul_pos ht hpos]
  omega

theorem asymptotic_clean_threshold (d t bad : ℤ)
    (ht : 40 ≤ t) (hfloor : (t-1)^2 < d)
    (hbad : 4*bad ≤ 3*d+4*t) :
    bad < d-8*t := by
  have h : 36*t ≤ (t-1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ t-40 by omega) (show 0 ≤ t+2 by omega)]
  omega

theorem asymptotic_mass_bound (d m p pj pk t : ℤ)
    (hm : 2*(d-8*t) ≤ m) (hj : d-8*t ≤ pj) (hk : d-8*t ≤ pk)
    (hbudget : m-2+pj+pk ≤ p) :
    4*d-32*t-2 ≤ p := by omega

theorem asymptotic_loop_trade_entry (ui uj zi zj : ℤ) :
    -(ui+zi)*uj-ui*(uj+zj)+2*ui*uj = -zi*uj-ui*zj := by ring

theorem asymptotic_completion_cycles (q p t cycles : ℤ)
    (hgap : 4*(q+1)-32*t-2 ≤ p) (hcap : p ≤ 20*cycles) :
    4*q+2-32*t ≤ 20*cycles := by omega

end Erdos552

#print axioms Erdos552.asymptotic_opposite_witness
#print axioms Erdos552.asymptotic_opposite_capacity
#print axioms Erdos552.asymptotic_clean_bad_count
#print axioms Erdos552.asymptotic_clean_threshold
#print axioms Erdos552.asymptotic_mass_bound
#print axioms Erdos552.asymptotic_loop_trade_entry
#print axioms Erdos552.asymptotic_completion_cycles
