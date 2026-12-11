import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The two-clique signed vectors produce an integer adjacency kernel vector. -/
theorem odd_label_integer_kernel {ι : Type*} [Fintype ι]
    (A : ι → ι → ℤ) (f z w : ι → ℤ)
    (hf : ∀ i, (∑ j, A i j*f j)=2*z i)
    (hw : ∀ i, (∑ j, A i j*w j)=-z i)
    (i : ι) :
    (∑ j, A i j*(f j+2*w j))=0 := by
  calc
    _ = ∑ j, (A i j*f j+2*(A i j*w j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j, A i j*f j)+2*(∑ j, A i j*w j) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 0 := by rw [hf,hw]; ring

/-- The second original Gram equation fixes the signed leave image. -/
theorem odd_label_leave_quotient {ι : Type*} [Fintype ι]
    (A L : ι → ι → ℤ) (f z w : ι → ℤ) (a : ℤ)
    (hz : ∀ i, (∑ j, A i j*z j)=a*f i-w i)
    (hw : ∀ i, (∑ j, A i j*w j)=-z i)
    (hgram : ∀ i, (∑ j, A i j*(∑ k, A j k*w k)) =
      (2*a-1)*w i-(∑ j, L i j*w j))
    (i : ι) :
    (∑ j, L i j*w j)=a*f i+(2*a-2)*w i := by
  have h := hgram i
  simp_rw [hw, mul_neg, Finset.sum_neg_distrib, hz] at h
  linarith only [h]

/-- Each label has exactly a internal and a-1 crossing leave incidences. -/
theorem odd_label_equitable_counts (a internal crossing : ℤ)
    (hdegree : internal+crossing=2*a-1)
    (hsigned : internal=a) :
    internal=a ∧ crossing=a-1 := by omega

/-- A hollow 1-regular graph on one middle side forces odd a. -/
theorem odd_label_two_clique_hollow_parity (a pairs : ℤ)
    (h : a+1=2*pairs) : a%2=1 := by omega

/-- Degree counting and the parallel-label capacity imply the cut lower bound. -/
theorem odd_label_rank_cut_bound (a b e internal r : ℤ)
    (hdeg : b*(2*a-1)=2*internal+e)
    (hcap : 4*internal ≤ b*(b-1)*(r+1)*(r+2)) :
    2*b*(2*a-1)-b*(b-1)*(r+1)*(r+2) ≤ 2*e := by
  nlinarith only [hdeg,hcap]

end Erdos552

#print axioms Erdos552.odd_label_integer_kernel
#print axioms Erdos552.odd_label_leave_quotient
#print axioms Erdos552.odd_label_equitable_counts
#print axioms Erdos552.odd_label_two_clique_hollow_parity
#print axioms Erdos552.odd_label_rank_cut_bound
