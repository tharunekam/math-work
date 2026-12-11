import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Signed propagation on the actual original adjacency operator.
    The two centered Gram equations and first adjacency identity force
    the third signed vector to have its image supported on the high class. -/
theorem odd_label_signed_propagation {ι : Type*} [Fintype ι]
    (A : ι → ι → ℤ) (f z w : ι → ℤ) (a : ℤ)
    (hf : ∀ i, (∑ j, A i j * f j) = 2*z i)
    (hff : ∀ i, (∑ j, A i j * (∑ k, A j k * f k)) =
      2*a*f i-2*w i)
    (hzz : ∀ i, (∑ j, A i j * (∑ k, A j k * z k)) =
      (2*a+1)*z i)
    (i : ι) :
    (∑ j, A i j*w j) = -z i := by
  have hz (v : ι) : (∑ j, A v j*z j) = a*f v-w v := by
    have h := hff v
    simp_rw [hf] at h
    have heq : (∑ j, A v j*(2*z j)) = 2*(∑ j, A v j*z j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq] at h
    linarith only [h]
  have h := hzz i
  simp_rw [hz] at h
  have heq : (∑ j, A i j*(a*f j-w j)) =
      a*(∑ j, A i j*f j)-(∑ j, A i j*w j) := by
    calc
      _ = ∑ j, (a*(A i j*f j)-A i j*w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq, hf i] at h
  linarith only [h]

/-- Even component sizes and the simple label graph force two equal components. -/
theorem odd_label_two_components (a b c : ℤ)
    (hb : a+1 ≤ b) (hc : a+1 ≤ c)
    (hs : b+c=2*a+2) (he : b%2=0) :
    b=a+1 ∧ c=a+1 ∧ a%2=1 := by omega

/-- The signed propagation contradicts the odd low-class internal degree. -/
theorem odd_label_internal_parity (a u v : ℤ)
    (ha : a%2=1) (hdeg : u+v=a-2) (hbal : u-v=0) : False := by
  omega

/-- The crossing count of a matching has the parity of the covered labels. -/
theorem odd_label_matching_cut_parity (b internal crossing omitted : ℤ)
    (h : 2*internal+crossing+omitted=b) :
    crossing%2=(b-omitted)%2 := by omega

/-- The high-row incidence capacity on an odd cut forces a large cut. -/
theorem odd_label_odd_cut_bound (a e y : ℤ)
    (ha : 2 ≤ a) (hy : y ≤ (a+1)^2)
    (hcap : a*(2*a+1)-y ≤ (a+1)*e) :
    a-1 ≤ e := by
  by_contra! h
  have he : e ≤ a-2 := by omega
  have hm := mul_nonneg (show 0 ≤ a+1 by linarith) (show 0 ≤ a-2-e by linarith)
  nlinarith only [hcap,hy,hm]

/-- At sufficiently large orders a two-edge cut cannot have intermediate even size. -/
theorem odd_label_two_edge_cut_size (a b : ℤ)
    (ha : 10 ≤ a) (hb : 4 ≤ b) (hc : b ≤ a-2)
    (hcap : b*(a+1-b) ≤ 2*(a+1)) : False := by
  have hm := mul_nonneg (show 0 ≤ b-4 by linarith) (show 0 ≤ a-2-b by linarith)
  nlinarith only [ha,hc,hcap,hm]

/-- A parallel-label principal block has a quadratic entrywise annihilator
    whose value is twice the identity matrix. -/
theorem odd_label_parallel_hadamard {ι : Type*} [DecidableEq ι]
    (P : ι → ι → ℤ)
    (hd : ∀ i, P i i=0)
    (ho : ∀ i j, i≠j → P i j=1 ∨ P i j=2)
    (i j : ι) :
    (P i j)^2-3*P i j+2 = if i=j then 2 else 0 := by
  by_cases h : i=j
  · subst j
    simp [hd]
  · rcases ho i j h with h1|h2
    · norm_num [h,h1]
    · norm_num [h,h2]

/-- Rank subadditivity plus the symmetric tensor rank bound. -/
theorem odd_label_parallel_rank_budget (r k t : ℤ)
    (ht : 0 ≤ t) (hr : t ≤ r)
    (h : 2*k ≤ t*(t+1)+2*t+2) :
    2*k ≤ (r+1)*(r+2) := by
  have hm := mul_nonneg (show 0 ≤ r-t by linarith) (show 0 ≤ r+t+3 by linarith)
  nlinarith only [h,hm]

end Erdos552

#print axioms Erdos552.odd_label_signed_propagation
#print axioms Erdos552.odd_label_two_components
#print axioms Erdos552.odd_label_internal_parity
#print axioms Erdos552.odd_label_matching_cut_parity
#print axioms Erdos552.odd_label_odd_cut_bound
#print axioms Erdos552.odd_label_two_edge_cut_size
#print axioms Erdos552.odd_label_parallel_hadamard
#print axioms Erdos552.odd_label_parallel_rank_budget
