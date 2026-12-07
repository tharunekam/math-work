import Init.Omega

namespace EighteenBalancedDescent

theorem tight_count (b q : Int) (parityBudget : q ≤ 8)
    (deficitBudget : 2 * (15 - b) - q ≤ 12) : 5 ≤ b := by omega

theorem tight_holes_overlap (b : Int) (hb : 5 ≤ b) : 18 < 4*b := by omega

theorem third_deficit (g d : Int) (cap : g ≤ 256) (h : g = 255 + d)
    (hd : 0 ≤ d) : d = 0 ∨ d = 1 := by omega

theorem all_tight_hole (e h : Int) (hh : h = 18 - 12 + 6 - 1)
    (hg : 2*e - h = 255) : e = 133 ∧ h = 11 := by omega

theorem odd_third (x y hz : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (size : 8 = 11 - hz + x + y)
    (ex : hz - x = 2 ∨ hz - x = 4)
    (ey : hz - y = 2 ∨ hz - y = 4) : x = 1 ∧ y = 1 ∧ hz = 5 := by omega

theorem odd_restricted_degree (a b k h : Int)
    (x : h = 4 - 2*a - 2*b - (2*k+1)) : h ≠ 2 := by omega

theorem zero_max_deletion (tot b : Int) (allSmall : tot ≤ 12*191)
    (old : tot = 9*b) (hb : 255 ≤ b) : False := by omega

theorem uniform_ordinary_degree (p totalOther : Int) (bound : p ≤ 33)
    (other : totalOther ≤ 11*33) (sum : p+totalOther=3*132) : p=33 := by omega

theorem excluded_rank17 (g17 deletionSum : Int) (sum : deletionSum = 14*g17)
    (cap : deletionSum ≤ 17*643) : g17 ≤ 780 := by omega

theorem rank16_from_fifteen (g16 deletionSum : Int) (sum : deletionSum = 13*g16)
    (cap : deletionSum ≤ 16*523) : g16 ≤ 643 := by omega

end EighteenBalancedDescent
