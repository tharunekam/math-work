import Mathlib

/-! Scalar helpers for the order-sixteen partial incidence reduction.
The geometry and finite search are separate, not kernel-verified here. -/
namespace MO364725.Resume.RankSixteen

theorem degree_bound (d : ℕ) (h : 3*d ≤ 16) : d ≤ 5 := by omega

theorem degree_five_coverage (c e : ℕ) (hc : c ≤ 11)
    (he : 20 ≤ e) (hcap : e ≤ 2*c) :
    (c = 10 ∧ e = 20) ∨ (c = 11 ∧ e ≤ 22) := by omega

theorem degree_five_full_coverage (e extra : ℕ)
    (he : 20 ≤ e) (hcap : e+2*extra ≤ 22) : extra ≤ 1 := by omega

theorem surplus_profile (a c s : ℕ) (ha : 2*s ≤ a)
    (hc : 2*s ≤ c) (hn : a+c+s = 16) :
    s ≤ 3 ∧ (s = 3 → (a = 6 ∧ c = 7) ∨ (a = 7 ∧ c = 6)) := by omega

theorem surplus_one_small_side (a c : ℕ) (ha : 6 ≤ a)
    (hc : 6 ≤ c) (hn : a+c+1 = 16) :
    a = 6 ∨ a = 7 ∨ c = 6 ∨ c = 7 := by omega

theorem label_profile (u v : ℕ) (h : 2*u+3*v = 16) :
    (u = 8 ∧ v = 0) ∨ (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 4) := by omega

theorem seven_label_grade (k : ℕ) (hlo : 32 ≤ 16*(k-1))
    (hhi : 16*(k-1) ≤ 64) : k = 3 ∨ k = 4 ∨ k = 5 := by omega

theorem eight_label_grade (k : ℕ) (hlo : 32 ≤ 16*(k-1))
    (hhi : 16*(k-1) ≤ 80) : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega

theorem seven_label_graph (a b c d e : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hc : 4 ≤ c) (hd : 4 ≤ d) (he : 4 ≤ e)
    (h : 12+a+b+c+d+e = 32) :
    a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 4 ∧ e = 4 := by omega

theorem eight_label_graph (a b c d e f g h : ℕ)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c) (hd : 4 ≤ d)
    (he : 4 ≤ e) (hf : 4 ≤ f) (hg : 4 ≤ g) (hh : 4 ≤ h)
    (hs : a+b+c+d+e+f+g+h = 32) :
    a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 4 ∧ e = 4 ∧ f = 4 ∧ g = 4 ∧ h = 4 := by omega

#print axioms degree_bound
#print axioms degree_five_coverage
#print axioms degree_five_full_coverage
#print axioms surplus_profile
#print axioms surplus_one_small_side
#print axioms label_profile
#print axioms seven_label_grade
#print axioms eight_label_grade
#print axioms seven_label_graph
#print axioms eight_label_graph
end MO364725.Resume.RankSixteen
