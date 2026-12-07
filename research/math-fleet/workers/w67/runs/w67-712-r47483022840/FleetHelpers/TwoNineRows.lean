import Std.Tactic
namespace TwoNineRows
theorem centre_bound (p O R : Int) (h : p + O + R = 1722)
    (ho : 9 * (p - 1) ≤ O) (hr : 819 ≤ R) : p ≤ 91 := by omega
theorem retained_degree (p : Int) (h : 2 * 483 + (91 - p) ≤ 1046) :
    403 ≤ 574 - 91 - 91 + p := by omega
theorem missing_cross_pairs (T U Os q : Int) (h : T+U=2) (hu : 0≤U)
    (hO : 9-T≤Os) (hq : q≤T) : q<Os := by omega
theorem disjoint_destinations (T U Os Rs : Int) (h : T+U=2)
    (hO : 9-T≤Os) (hR : 9-U≤Rs) : 15≤Os+Rs-1 := by omega
end TwoNineRows
