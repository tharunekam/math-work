import Mathlib

namespace Erdos132.NearConvexCounts

/-- An even saturated palette leaves exactly one pair for its rare length. -/
theorem no_spare_edge (m rare excess : ℕ) (hm : 1≤m) (realized : 1≤rare)
    (partition : (m-1)*(2*m+1)+rare+excess=m*(2*m-1)) : rare=1 ∧ excess=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have a : (j+1)-1=j := by omega
  have b : 2*(j+1)-1=2*j+1 := by omega
  rw [a,b] at partition
  constructor <;> nlinarith

theorem odd_core_budget (n h D : ℕ) (odd : n%2=1) (eleven : 11≤n)
    (one : h+1=n) (few : D≤n/2) : D≤h/2 ∧ 8≤h ∧ 2*n<3*h := by omega

theorem even_deleted_budget (n h D : ℕ) (even : n%2=0) (twelve : 12≤n)
    (lower : n≤h+2) (upper : h<n) (lost : D+1≤n/2) :
    D≤h/2 ∧ 8≤h ∧ 2*n<3*h := by omega

theorem nonagon_denominator (n : ℕ) (big : 11≤n) (small : n≤13) : 2*n<3*9 := by omega

/-- Using integral half-counts improves the outer cutoff from 51 to 49. -/
theorem refined_outer (t E l r : ℕ) (mass : l+r=E) (dense : t/2≤E)
    (hl : 6*l≤t+24) (hr : 6*r≤t+24) : t≤49 := by omega

theorem refined_inner (t E l r : ℕ) (mass : l+r=E) (dense : t/2≤E)
    (hl : 6*l≤t+10) (hr : 6*r≤t+10) : t≤21 := by omega

#print axioms no_spare_edge
#print axioms odd_core_budget
#print axioms even_deleted_budget
#print axioms nonagon_denominator
#print axioms refined_outer
#print axioms refined_inner

end Erdos132.NearConvexCounts
