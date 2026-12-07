import Mathlib

namespace FleetHelpers.UnmarkedOwnerSpending

theorem remaining {u s e c h ra rb : ℝ}
    (hs : 8 * min u s ≤ 3 * e) (he : e + 2*c + h + u = 2-ra-rb) :
    ra+rb+h+2*c ≤ 2-u-(8/3)*min u s := by
  linarith

theorem under_sixth {u s e c h ra rb : ℝ} (hu : 1/2 < u) (hs : 1/2 < s)
    (hb : 8 * min u s ≤ 3 * e) (he : e + 2*c + h + u = 2-ra-rb) :
    ra+rb+h+2*c < 1/6 := by
  have hm : (1/2 : ℝ) < min u s := lt_min hu hs
  linarith [remaining hb he]

theorem shared_mark {c h ra rb : ℝ} (ha : 0 ≤ ra) (hb : 0 ≤ rb)
    (hh : 0 ≤ h) (ht : ra+rb+h+2*c < 1/6) : c < 1/12 := by
  linarith

theorem hidden_targets {c h ra rb : ℝ} (ha : 0 ≤ ra) (hb : 0 ≤ rb)
    (hc : 0 ≤ c) (ht : ra+rb+h+2*c < 1/6) : h < 1/6 := by
  linarith

theorem outside_mass {u s d : ℝ} (hu : 1/2 < u) (hs : 1/2 < s)
    (hb : 8 * min u s ≤ 3 * (s+d)) : 4/3-s < d := by
  have hm : (1/2 : ℝ) < min u s := lt_min hu hs
  linarith

end FleetHelpers.UnmarkedOwnerSpending
