import Mathlib

/-! Helpers for the arbitrary-ground order-seventeen degree-five exclusion.
The physical incidence reduction is a separate ordinary mathematical argument. -/
namespace MO364725.Resume.RankSeventeen

theorem degree_bound (d : ℕ) (_h : 3*d ≤ 17) : d ≤ 5 := by omega

theorem degree_five_profile (c e l t h A B H : ℕ)
    (_hc : c ≤ 12) (_he : 20 ≤ e) (_cap : e ≤ 2*c)
    (_rows : c+l+t+h = 12) (_extras : A+B+H = 6)
    (_slots : e+2*A ≤ 2*c+2*l) (_two : B ≤ 3*t) (_high : H = 0) :
    c = 10 ∧ e = 20 ∧ l = 0 ∧ t = 2 ∧ h = 0 ∧ A = 0 ∧ B = 6 := by
  omega

theorem endpoint_packing {α : Type*} [DecidableEq α]
    (C Q P S : Finset α) (hQ : Q ⊆ C) (hP : P ⊆ C) (hS : S ⊆ C)
    (hQP : Disjoint Q P) (hQS : Disjoint Q S) (hPS : Disjoint P S)
    (_p : 2 ≤ P.card) (_s : 2 ≤ S.card) : Q.card + 4 ≤ C.card := by
  have hdis : Disjoint (Q ∪ P) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxs
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp hQS hx hxs
    · exact Finset.disjoint_left.mp hPS hx hxs
  have hsub : (Q ∪ P) ∪ S ⊆ C := Finset.union_subset (Finset.union_subset hQ hP) hS
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hQP] at hcard
  omega

theorem disjoint_coface_overlap (overlap : ℕ)
    (_size : 12 ≤ 10 + overlap) (_profile : overlap = 0 ∨ overlap = 1 ∨ overlap = 3) :
    overlap = 3 := by omega

#print axioms degree_bound
#print axioms degree_five_profile
#print axioms endpoint_packing
#print axioms disjoint_coface_overlap
end MO364725.Resume.RankSeventeen
