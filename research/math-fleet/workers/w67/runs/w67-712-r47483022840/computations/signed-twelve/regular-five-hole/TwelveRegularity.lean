prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.TwelveRegularity

theorem twelve_deficit_sum (p h : Int) (hp : p = 3 * 129)
    (hh : h = 3 * 5) : p - 2 * h - 12 * 29 = 9 := by omega

theorem single_deletion_tilt (p h : Int) (hc : 119 - (p - 2 * h) ≤ 90) :
    29 ≤ p - 2 * h := by omega

theorem tight_single_predecessor (p h : Int) (hr : p - 2 * h = 29)
    (hh : h = 1) : 129 - p = 98 ∧ 5 - h = 4 := by omega

theorem tight_isolate_predecessor (p h : Int) (hr : p - 2 * h = 29)
    (hh : h = 0) : 129 - p = 100 ∧ 5 - h = 5 := by omega

theorem first_isolate_slack_predecessor (p h : Int) (hr : p - 2 * h = 30)
    (hh : h = 0) : 129 - p = 99 ∧ 5 - h = 5 := by omega

theorem signed_degree_lower (p h : Int) (hh : 0 ≤ h)
    (hbase : 29 ≤ p - 2 * h)
    (hz : h = 0 → 31 ≤ p) (ho : h = 1 → 32 ≤ p) :
    31 ≤ p - h := by omega

theorem exact_signed_degree (p h other : Int)
    (hvertex : 31 ≤ p - h) (hothers : 11 * 31 ≤ other)
    (htotal : p - h + other = 3 * (129 - 5)) : p - h = 31 := by omega

theorem regular_hole_degree (p h : Int) (hr : p - h = 31)
    (hbase : 29 ≤ p - 2 * h) : h ≤ 2 := by omega

theorem regular_histogram (isolates singles doubles : Int)
    (horder : isolates + singles + doubles = 12)
    (hholes : singles + 2 * doubles = 15) :
    doubles = isolates + 3 ∧ singles = 9 - 2 * isolates := by omega

theorem regular_pair_weight (q s : Int) (hdegree : 37 + s - q = 31) :
    q = 6 + s := by omega

theorem eleven_deficit_sum (p h : Int) (hp : p = 3 * 96)
    (hh : h = 3 * 3) : p - 2 * h - 11 * 24 = 6 := by omega

theorem tight_eleven_isolate_predecessor (p h : Int)
    (ht : p - 2 * h = 24) (hh : h = 0) :
    96 - p = 72 ∧ 3 - h = 3 := by omega

end FleetHelpers.TwelveRegularity
