import Mathlib

/-! Order-seventeen high-coverage degree-four helpers. Physical incidence
classification and orientation are separate ordinary mathematical arguments. -/
namespace MO364725.Resume.SeventeenHighCoverage

theorem high_coverage_profile (c e l t A B : ℕ)
    (_hc : 11 ≤ c) (_he : 16 ≤ e) (_rows : c+l+t = 13)
    (_extras : A+B = 8) (_slots : e+2*A ≤ 2*c+2*l)
    (_two : B ≤ 3*t) :
    c = 11 ∧ l = 0 ∧ t = 2 ∧ (B = 5 ∨ B = 6) := by omega

theorem common_coface_saturation (e A : ℕ)
    (_he : 16 ≤ e) (_ha : A = 3) (_slots : e+2*A ≤ 22) :
    e = 16 ∧ e+2*A = 22 := by omega

theorem common_endpoint_capacity (q v : ℕ)
    (_q : 9 ≤ q) (_v : v ≤ 8) (_slots : 2*q ≤ 2*v) : False := by omega

theorem distinct_overlap (o : ℕ)
    (_rows : 12 ≤ 11+o) (_packing : o = 3 → 9+4 ≤ 11)
    (_profile : o = 0 ∨ o = 1 ∨ o = 3) : o = 1 := by omega

theorem forced_endpoints {α : Type*} [DecidableEq α]
    (S E : Finset α) (h : S ⊆ E) (hs : 10 ≤ S.card)
    (he : E.card ≤ 10) : S = E := by
  apply Finset.eq_of_subset_of_card_le h
  omega

#print axioms high_coverage_profile
#print axioms common_coface_saturation
#print axioms common_endpoint_capacity
#print axioms distinct_overlap
#print axioms forced_endpoints
end MO364725.Resume.SeventeenHighCoverage
