prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.RegularOneThirty

theorem orderTenSigned (q F : Int) (h : F = 124 - 31 - 31 + q) :
    F = 62 + q := by omega

theorem pairEightTen (q F H E : Int) (hq : q = 8) (hF : F = 62 + q)
    (hE : E = F + H) (ht : E - 2 * H ≤ 66) (cap : E ≤ 75)
    (gap : H = 5 → E ≤ 73) : H = 4 ∧ E = 74 := by omega

theorem twoIncidentHoles (a b c : Int) (h : 6 - a - b + c = 4) :
    a + b - c = 2 := by omega

theorem pairEightSharedAtMostOne (q c f : Int)
    (hq : q = 8) (hf : f = 10 - q - 2 * c) (nonneg : 0 ≤ f) :
    c ≤ 1 := by omega

theorem holeProfiles (a b c : Int) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c) (cin : c ≤ a) (cmax : c ≤ 1) (hu : a + b - c = 2) :
    (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨
      (a = 1 ∧ b = 2 ∧ c = 1) := by omega

theorem projectedCounts (p h : Int) (reg : p - h = 31) :
    130 - p = 99 - h := by omega

theorem newVertexForkIncidence (p h a m forks : Int)
    (regular : p + a - (h + m) = 31) (partition : a + m + forks = 10) :
    2 * m = 10 - (31 + h - p) - forks := by omega

theorem holeDegreeCap (p h : Int) (reg : p - h = 31)
    (oldCap : 118 - (p - 2*h) ≤ 90) : h ≤ 3 := by omega

theorem tripleVertexPair (q hrem : Int) (nonneg : 0 ≤ hrem)
    (tilted : 24 ≤ 31 - q - hrem)
    (isolate : hrem = 0 → 25 ≤ 31 - q) :
    q ≤ 6 ∧ q ≤ 7 - hrem := by omega

theorem pairSevenIsolates (F H E q : Int) (hq : q = 7)
    (hF : F = 62 + q) (hH : H = 6) (hE : E = F + H) :
    E = 75 := by omega

end FleetHelpers.RegularOneThirty
