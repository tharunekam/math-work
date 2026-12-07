import Init.Omega
namespace FleetHelpers.BalancedFourteenRows
theorem uOutsideU (c l : Int) (hc : 46-c≤36) (hl : l≤2)
    (small : 10+l≤11 → 125+c≤134) : l=2 := by omega
theorem uOutsideV (c l : Int) (hc : 46-c≤37) (hl : l≤2)
    (hq : c-l≤8) (small : 8+l≤9 → 124+c≤132) : l=2 := by omega
theorem vOutsideU (c l : Int) (hc : 47-c≤36) (hl : l≤2)
    (small : 8+l≤11 → 124+c≤134) : False := by omega
theorem vOutsideV (c l : Int) (hc : 47-c≤37) (hq : c-l≤7)
    (capacity : c+l≤12) : False := by omega
end FleetHelpers.BalancedFourteenRows
