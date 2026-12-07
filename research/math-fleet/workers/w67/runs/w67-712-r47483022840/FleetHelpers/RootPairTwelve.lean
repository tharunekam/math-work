prelude
import Init.Omega

namespace RootPairTwelve

theorem eleven_lower (e p : Nat) (h : e + p = 133)
    (five : 8 * e + 36 * p ≤ 2310) : 89 ≤ e := by omega

theorem ten_lower (a b c : Nat) (total : a + b + c = 133)
    (two : a + 8*b + 36*c ≤ 840) (one : 14*a + 28*b ≤ 2940) : 48 ≤ a := by omega

theorem degree_lower (e p : Nat) (h : e + p = 133)
    (five : 28 * e ≤ 3234) : 18 ≤ p := by omega

theorem blue_lower (e m : Nat) (dense : 89 ≤ e)
    (matching : m ≤ 12 → e ≤ 84) : 13 ≤ m := by omega

theorem defect_budget (m bad : Nat) (c : 13 ≤ m)
    (budget : m + bad ≤ 14) : bad ≤ 1 := by omega

theorem rr_impossible (d bad m : Nat) (dense : 18 ≤ d)
    (budget : m + bad ≤ 14) (blue : 13 ≤ m)
    (cover : d ≤ 10 * bad) : False := by omega

theorem minority_eighteen (e m : Nat) (dense : 133 ≤ e)
    (small : m ≤ 18) (bound : m ≤ 18 → e ≤ 132) : False := by omega

end RootPairTwelve
