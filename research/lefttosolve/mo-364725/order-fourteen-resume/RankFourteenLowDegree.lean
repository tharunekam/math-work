import Mathlib

/-! Scalar helpers for the order-fourteen physical sparse-pivot reduction.
The geometric incidence arguments and finite search are separate. -/
namespace MO364725.Resume.RankFourteen

theorem degree_bound (n d : ℕ) (hn : n ≤ 14) (h : 3*d ≤ n) : d ≤ 4 := by
  omega

theorem four_degree_slack (n o c e : ℕ)
    (hn : n ≤ 14) (ho : n = 4+o) (hc : c ≤ o)
    (he : 16 ≤ e) (hcap : e ≤ 2*c) :
    8 ≤ c ∧ o ≤ 10 ∧
      (c = o ∨ o = c+1 ∨ (c = 8 ∧ o = 10 ∧ e = 16)) := by
  omega

theorem no_all_covered (n o e extra : ℕ)
    (_hn : n ≤ 14) (ho : n = 4+o) (he : 16 ≤ e)
    (hextra : n = 9+extra) (hslots : e+2*extra ≤ 2*o) : False := by
  omega

theorem no_one_exception_two_external (n o c e one two : ℕ)
    (_hn : n ≤ 14) (ho : n = 4+o) (hc : o = c+1)
    (he : 16 ≤ e) (hextra : n = 9+one+two)
    (hslots : e+2*one ≤ 2*c) (htwo : two ≤ 3) : False := by
  omega

theorem no_one_exception_other (n o c e extra : ℕ)
    (hn : n ≤ 14) (ho : n = 4+o) (hc : o = c+1)
    (he : 16 ≤ e) (hextra : n = 9+extra)
    (hslots : e+extra ≤ 2*c) : False := by
  omega

theorem cubic_label_profile (n a c s : ℕ)
    (hn : n ≤ 14) (hs : 0 < s) (hsize : n = a+s+c)
    (ha : 2*s ≤ a) (hc : 2*s ≤ c)
    (hpairA : 6*(a-s) ≤ a*(a-1))
    (hpairC : 6*(c-s) ≤ c*(c-1)) :
    s = 2 ∨ (s = 1 ∧ 6 ≤ a ∧ 6 ≤ c ∧ (a = 6 ∨ c = 6)) := by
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
    (hmin : 10 ≤ n) (hmax : n ≤ 14) (hedges : 3*n = 6*labels) :
    (n = 10 ∧ labels = 5) ∨ (n = 12 ∧ labels = 6) ∨
      (n = 14 ∧ labels = 7) := by omega

theorem seven_label_grade (k : ℕ)
    (hlo : 7*4 ≤ 14*(k-1)) (hhi : 14*(k-1) ≤ 7*8) :
    k = 3 ∨ k = 4 ∨ k = 5 := by omega

theorem two_cofactor_bound (d u v : ℤ)
    (h : d = u+v) (hu : |u| ≤ 32) (hv : |v| ≤ 32) : |d| ≤ 64 := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> omega

#print axioms degree_bound
#print axioms four_degree_slack
#print axioms no_all_covered
#print axioms no_one_exception_two_external
#print axioms no_one_exception_other
#print axioms cubic_label_profile
#print axioms cubic_component_size
#print axioms seven_label_grade
#print axioms two_cofactor_bound
end MO364725.Resume.RankFourteen
