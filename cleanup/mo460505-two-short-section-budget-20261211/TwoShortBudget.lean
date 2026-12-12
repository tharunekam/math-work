import Mathlib

namespace MO460505.TwoShortBudget

theorem weight_bound (W δ E M C : ℤ)
    (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hE : E = 107 - 3 * W + δ) (hM : M = 108 - W)
    (hC : 2 * M ≤ C) (hcap : C ≤ 4 * E) : W ≤ 21 := by
  omega

theorem point_cost (w r e : ℤ)
    (hw : 1 ≤ w) (hr : r ≤ 2) (he : e = 1 + 3 * w - r) :
    2 * w ≤ e := by
  omega

theorem slack_identity (W δ E M C A B Z : ℤ)
    (hE : E = 107 - 3 * W + δ) (hM : M = 108 - W)
    (hC : C = 2 * M + A + B) (hAll : C + Z = 4 * E) :
    A + B + Z = 212 - 10 * W + 4 * δ := by
  omega

theorem support_bound (W δ P A B Z : ℤ)
    (hA : A = 108 - W - P)
    (hslack : A + B + Z = 212 - 10 * W + 4 * δ)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) :
    9 * W - 104 - 4 * δ ≤ P := by
  omega

theorem separated_bound (δ P A B Z F : ℤ)
    (hA : A = 87 - P) (hslack : A + B + Z = 2 + 4 * δ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hZ0 : 0 ≤ Z)
    (hF : P - A - B ≤ F) :
    83 - 8 * δ ≤ F := by
  omega

end MO460505.TwoShortBudget

#print axioms MO460505.TwoShortBudget.weight_bound
#print axioms MO460505.TwoShortBudget.point_cost
#print axioms MO460505.TwoShortBudget.slack_identity
#print axioms MO460505.TwoShortBudget.support_bound
#print axioms MO460505.TwoShortBudget.separated_bound
