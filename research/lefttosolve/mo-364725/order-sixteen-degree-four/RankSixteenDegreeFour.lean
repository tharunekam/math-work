import Mathlib

/-! Scalar lemmas for the order-sixteen degree-four coverage reduction.
The physical incidence argument is separate. -/
namespace MO364725.Resume.RankSixteenDegreeFour

theorem coverage_range (c e : ℕ) (hc : c ≤ 12)
    (he : 16 ≤ e) (hcap : e ≤ 2*c) : 8 ≤ c ∧ c ≤ 12 := by omega

theorem one_external_bound (c e l a : ℕ) (he : 16 ≤ e)
    (hs : e+2*a ≤ 2*c+2*l) : 8+a ≤ c+l := by omega

theorem full_coverage_impossible (a : ℕ) (h : 8+a ≤ 12) : a ≤ 4 := by omega

theorem one_exception_impossible (l t a b : ℕ)
    (h : l+t = 1) (ha : a ≤ 3+l) (hb : b ≤ 3*t) : a+b ≤ 6 := by omega

theorem two_exception_profile (l t a b : ℕ)
    (h : l+t = 2) (ha : a ≤ 2+l) (hb : b ≤ 3*t)
    (hn : a+b = 7) : t = 2 := by omega

theorem three_exception_profile (l t a b : ℕ)
    (h : l+t = 3) (ha : a ≤ 1+l) (hb : b ≤ 3*t)
    (hn : a+b = 7) : 2 ≤ t := by omega

theorem outside_triple_impossible (q c : ℕ) (hq : 6 ≤ q)
    (hc : c ≤ 9) (h : q+4 ≤ c) : False := by omega

theorem seven_coface_ridges (s d t : ℕ)
    (hn : s+d+t = 7) (hi : s+2*d+3*t = 9) :
    12 ≤ 2*s+d := by omega

theorem six_coface_ridges (s d : ℕ)
    (hn : s+d = 6) (hi : s+2*d = 9) : s = 3 ∧ d = 3 := by omega

theorem saturated_case (c e : ℕ) (hc : 8 ≤ c) (h : c ≤ 8)
    (he : 16 ≤ e) (hcap : e ≤ 2*c) : c = 8 ∧ e = 16 := by omega

#print axioms coverage_range
#print axioms one_external_bound
#print axioms full_coverage_impossible
#print axioms one_exception_impossible
#print axioms two_exception_profile
#print axioms three_exception_profile
#print axioms outside_triple_impossible
#print axioms seven_coface_ridges
#print axioms six_coface_ridges
#print axioms saturated_case
end MO364725.Resume.RankSixteenDegreeFour
