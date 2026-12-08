import Mathlib

namespace W163.RevealBudget

theorem thirdUnique {G : Type*} [AddGroup G] (a b c d : G)
    (h : a + b + c = 0) (h' : a + b + d = 0) : c = d := by
  exact add_left_cancel (h.trans h'.symm)

theorem flatUnknown (j : ℕ) (h : j ≤ 3) : 3 * (j - 1) ≤ 2 * j := by
  omega

theorem firstFourCost :
    (1 / 4 : ℚ) * (1 / 2) + (3 / 4) * (9 / 20) + 1 / 5 = 53 / 80 := by
  norm_num

theorem heavyCosts :
    (53 / 80 : ℚ) < 4 / 6 ∧
    (53 / 80 : ℚ) + 1 / 6 < 5 / 6 ∧
    (53 / 80 : ℚ) + 2 / 6 < 6 / 6 := by
  norm_num

theorem lightBaseCosts :
    (1 / 2 : ℚ) + 1 / 6 = 4 / 6 ∧
    (1 / 2 : ℚ) + 1 / 4 + 1 / 12 = 5 / 6 ∧
    (1 / 2 : ℚ) + 1 / 4 + 1 / 5 + 1 / 20 = 6 / 6 := by
  norm_num

theorem telescope (d db dc g loss u ub uc n1 j mix b c : ℕ)
    (hd : d + loss = db + dc + g)
    (hu : u + 2*j + mix = ub + uc + n1)
    (hg : 6*g + n1 ≤ b*c + 2*j) :
    6*d + u + 6*loss + mix ≤ 6*db + ub + 6*dc + uc + b*c := by
  omega

#print axioms thirdUnique
#print axioms flatUnknown
#print axioms firstFourCost
#print axioms heavyCosts
#print axioms lightBaseCosts
#print axioms telescope

end W163.RevealBudget
