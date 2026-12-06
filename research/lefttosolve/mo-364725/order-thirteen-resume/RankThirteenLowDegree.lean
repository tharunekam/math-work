import Mathlib

/-! Arithmetic helpers for the order-thirteen physical sparse-pivot argument.
These do not formalize the geometric argument or the unrestricted original. -/
namespace MO364725.Resume.RankThirteen

theorem degree_bound (n d : ℕ) (hn : n ≤ 13) (h : 3*d ≤ n) : d ≤ 4 := by
  omega

theorem four_degree_slack (n outside covered incidences : ℕ)
    (hn : n ≤ 13) (hr : 4 + outside ≤ n) (hc : covered ≤ outside)
    (hi : 16 ≤ incidences) (hcap : incidences ≤ 2*covered) :
    8 ≤ covered ∧ outside ≤ 9 ∧
      (covered = outside ∨ (covered = 8 ∧ outside = 9 ∧ incidences = 16)) := by
  omega

theorem covered_case_impossible (n outside incidences extra : ℕ)
    (_hn : n ≤ 13) (hr : 4 + outside ≤ n) (hi : 16 ≤ incidences)
    (he : n = 9 + extra) (_hl : 12 ≤ n)
    (hslots : incidences + 2*extra ≤ 2*outside) : False := by
  omega

theorem exceptional_row_impossible (n extra : ℕ)
    (hn : 13 ≤ n) (he : n = 9 + extra) (hc : extra ≤ 3) : False := by
  omega

theorem cubic_label_profile (n a c s : ℕ)
    (hn : n ≤ 13) (hs : 0 < s) (hsize : n = a+s+c)
    (ha : 2*s ≤ a) (hc : 2*s ≤ c)
    (hpairA : 6*(a-s) ≤ a*(a-1))
    (hpairC : 6*(c-s) ≤ c*(c-1)) :
    s = 2 ∨ (s = 1 ∧ n = 13 ∧ a = 6 ∧ c = 6) := by
  have hcases : s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | h
  · have ha6 : 6 ≤ a := by
      by_contra h
      have ha5 : a ≤ 5 := by omega
      interval_cases a <;> norm_num at *
    have hc6 : 6 ≤ c := by
      by_contra h
      have hc5 : c ≤ 5 := by omega
      interval_cases c <;> norm_num at *
    right
    omega
  · exact Or.inl h

theorem cubic_component_size (n labels : ℕ)
    (hmin : 10 ≤ n) (hmax : n ≤ 13) (hedges : 3*n = 6*labels) :
    (n = 10 ∧ labels = 5) ∨ (n = 12 ∧ labels = 6) := by omega

theorem two_cofactor_bound (d u v : ℤ)
    (h : d = u+v) (hu : |u| ≤ 16) (hv : |v| ≤ 16) : |d| ≤ 32 := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> omega

#print axioms degree_bound
#print axioms four_degree_slack
#print axioms covered_case_impossible
#print axioms exceptional_row_impossible
#print axioms cubic_label_profile
#print axioms cubic_component_size
#print axioms two_cofactor_bound
end MO364725.Resume.RankThirteen
