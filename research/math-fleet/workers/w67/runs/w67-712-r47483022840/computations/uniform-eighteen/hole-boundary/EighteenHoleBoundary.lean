import Std

namespace Fleet.W67.EighteenHoleBoundary

theorem sharp_hole_count (h : Int) (signedCap : 484 - h ≤ 452)
    (forkTangent : 484 + 6 * 113 + h ≤ 1194) : h = 32 := by omega

theorem five_seven_rows (n6 n7 : Nat) (size : n6 + n7 = 18)
    (arcs : 6 * n6 + 7 * n7 = 113) : n6 = 13 ∧ n7 = 5 := by omega

theorem point_equation (t b u s g : Int) (balance : t = 5*b - 19-u+s-2*g)
    (t0 : 0 ≤ t) (u0 : 0 ≤ u) (g0 : 0 ≤ g)
    (b4 : b = 4) (s0 : s = 0) : g = 0 := by omega

theorem four_regular_points (good bsum ssum : Int)
    (localSum : good ≥ 5 * 18 - bsum - ssum) (btotal : bsum = 80)
    (stotal : ssum = 6) : good ≥ 4 := by omega

theorem fifteen_hole_cap (h touched sumG sumS : Int)
    (nonnegG : 0 ≤ sumG) (slack : sumS ≤ 6)
    (incidences : 15 + sumG - sumS ≤ 2*touched + 1)
    (partition : h + touched = 32) : h ≤ 28 := by omega

theorem equality_28 (touched sumG sumS : Int)
    (nonnegG : 0 ≤ sumG) (slack : sumS ≤ 6)
    (incidences : 15 + sumG - sumS ≤ 2*touched + 1)
    (partition : 28 + touched = 32) :
    touched = 4 ∧ sumG = 0 ∧ sumS = 6 := by omega

theorem no_two_blank_fives (t b u s g : Int)
    (sumIdentity : t = 5*b - 190 - u + s - 2*g) (blankDegrees : 50 ≤ b)
    (ordinarySlack : g ≤ 12) (signedSlack : 0 ≤ s) (sevenCount : 0 ≤ u)
    (incomingCapacity : t ≤ 35 - 2*u) : False := by omega

theorem regular_deletion_histogram (u t : Int) (highIncoming : t = 1-u) :
    5-u-t = 4 ∧ (7-u)-t = 6 ∧ 17-(5-u-t)-((7-u)-t) = 7 := by omega

end Fleet.W67.EighteenHoleBoundary
