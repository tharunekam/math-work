import Mathlib

/-! Scalar parts of the order-fifteen cubic obstruction. The physical
incidence and finite graph search are proved separately. -/
namespace MO364725.Resume.RankFifteen

theorem degree_bound (n d : ℕ) (hn : n ≤ 15) (h : 3*d ≤ n) :
    d ≤ 5 ∧ (d = 5 → n = 15) := by omega

theorem degree_five_tight (o c e : ℕ)
    (ho : o = 10) (hc : c ≤ o) (he : 20 ≤ e) (hcap : e ≤ 2*c) :
    c = 10 ∧ e = 20 := by omega

theorem degree_four_one_exception (c e one two : ℕ)
    (hc : c = 10) (he : 16 ≤ e) (hslots : e+2*one ≤ 2*c)
    (htwo : two ≤ 3) : one+two ≤ 5 := by omega

theorem s_one_small_side (a c : ℕ) (ha : 6 ≤ a) (hc : 6 ≤ c)
    (hsize : a+c+1 ≤ 15) :
    a = 6 ∨ a = 7 ∨ c = 6 ∨ c = 7 := by omega

theorem selected_pair_cap (a p q : ℕ)
    (ha : a = 6 ∨ a = 7)
    (hcount : p = 3*(a-1)) (hcross : q ≤ 2*(a-3))
    (hcap : 2*p ≤ 2*(3+q)+(a-3)*(a-4)) : False := by
  rcases ha with rfl | rfl <;> norm_num at * <;> omega

theorem surplus_profile (a c s : ℕ)
    (_hs : 0 < s) (ha : 2*s ≤ a) (hc : 2*s ≤ c)
    (hn : a+s+c = 15) :
    s ≤ 3 ∧ (s = 3 → a = 6 ∧ c = 6) := by omega

theorem label_profile (u v : ℕ) (h : 2*u+3*v = 15) :
    (u = 6 ∧ v = 1) ∨ (u = 3 ∧ v = 3) ∨ (u = 0 ∧ v = 5) := by
  omega

theorem seven_label_grade (k : ℕ)
    (hlo : 30 ≤ 15*(k-1)) (hhi : 15*(k-1) ≤ 60) :
    k = 3 ∨ k = 4 ∨ k = 5 := by omega

#print axioms degree_bound
#print axioms degree_five_tight
#print axioms degree_four_one_exception
#print axioms s_one_small_side
#print axioms selected_pair_cap
#print axioms surplus_profile
#print axioms label_profile
#print axioms seven_label_grade
end MO364725.Resume.RankFifteen
