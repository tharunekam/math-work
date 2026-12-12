import Mathlib

namespace MO460505.Q84DefectPencil

-- Norm-one vectors in the three-dimensional standard ternary dot product.
theorem norm_one : ∀ a b c : ZMod 3,
    a*a + b*b + c*c = 1 →
      (a ≠ 0 ∧ b = 0 ∧ c = 0) ∨
      (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ c ≠ 0) := by decide

-- A row space of rank r with a rank-one restricted form in dimension six
-- has radical dimension r-1, bounded by codimension 6-r.
theorem rank_bound (r : ℤ) (h : r-1 ≤ 6-r) : r ≤ 3 := by omega

-- Four lines through a centre would each meet the six-set in three
-- points if the centre belonged to it. Their incidence sum is nine.
theorem centre_excluded (a b c d : ℤ)
    (ha : 1 ≤ a ∧ a ≤ 4 ∧ a % 3 = 0)
    (hb : 1 ≤ b ∧ b ≤ 4 ∧ b % 3 = 0)
    (hc : 1 ≤ c ∧ c ≤ 4 ∧ c % 3 = 0)
    (hd : 1 ≤ d ∧ d ≤ 4 ∧ d % 3 = 0)
    (hs : a+b+c+d=9) : False := by omega

theorem two_rays (a b c d : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 3 ∧ a % 3 = 0)
    (hb : 0 ≤ b ∧ b ≤ 3 ∧ b % 3 = 0)
    (hc : 0 ≤ c ∧ c ≤ 3 ∧ c % 3 = 0)
    (hd : 0 ≤ d ∧ d ≤ 3 ∧ d % 3 = 0)
    (hs : a+b+c+d=6) :
    (a=3 ∧ b=3 ∧ c=0 ∧ d=0) ∨
    (a=3 ∧ b=0 ∧ c=3 ∧ d=0) ∨
    (a=3 ∧ b=0 ∧ c=0 ∧ d=3) ∨
    (a=0 ∧ b=3 ∧ c=3 ∧ d=0) ∨
    (a=0 ∧ b=3 ∧ c=0 ∧ d=3) ∨
    (a=0 ∧ b=0 ∧ c=3 ∧ d=3) := by omega

end MO460505.Q84DefectPencil

#print axioms MO460505.Q84DefectPencil.norm_one
#print axioms MO460505.Q84DefectPencil.rank_bound
#print axioms MO460505.Q84DefectPencil.centre_excluded
#print axioms MO460505.Q84DefectPencil.two_rays
