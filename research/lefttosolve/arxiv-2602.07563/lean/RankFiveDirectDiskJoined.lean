import RankFiveBoxDisk
import RankFiveDirectConsequence
import RankFiveDirectBindingJoined

noncomputable section

namespace WastlundRankFiveDirectDisk

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
open WastlundRankFiveBoxTransfer WastlundRankFiveBoxChart WastlundRankFiveBoxRecurrence

/-- The homogeneous numerator obtained directly from all twenty original
rank-five equations is nonzero throughout the enlarged closed disk. -/
theorem forward_closed {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    forwardNumerator m n ((m:ℂ)*n*u/5) ≠ 0 :=
  forward_of_identity WastlundRankFiveDirect.real_identity
    (fun hm hn u hu => WastlundRankFiveBoxDisk.closed hm hn u hu) hm hn u hu

/-- The same bound in the original spectral coordinate of the equations. -/
theorem spectral_closed {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (z : ℂ) (hz : ‖z‖ ≤ (26/125 : ℝ)*m*n) : forwardNumerator m n z ≠ 0 :=
  spectral_of_identity WastlundRankFiveDirect.real_identity
    (fun hm hn u hu => WastlundRankFiveBoxDisk.closed hm hn u hu) hm hn z hz

end WastlundRankFiveDirectDisk
