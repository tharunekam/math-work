import PrefixSweep
import VerifiedRankWindow
import SweepPilot21
import SweepBranch21
import SweepSingle22
import SweepSingle23

namespace FourTermInterval.DensitySweep

theorem checkedRanks : AffineRankSound := @Rank15.affine_upper (n := 90)

theorem upper_of_four_replays
    (width45 : ∀ {v : Nat → Bool}, Free v 45 → count v 0 45 ≤ 24)
    (h21 : jointCheck 21 19 = true) (h22 : jointCheck 22 18 = true)
    (h23 : jointCheck 23 17 = true) (h24 : jointCheck 24 16 = true)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 :=
  fromJointChecks checkedRanks width45 h21 h22 h23 h24 free

theorem selected21 {s : Nat → Bool} (hf : Free s 90)
    (selected : ∀ i∈Pilot21.prior,s i = true) : count s 45 45 ≤ 19 :=
  Pilot21.upper checkedRanks hf selected

theorem selected21Branch {s : Nat → Bool} (hf : Free s 90)
    (selected : ∀ i∈Branch21.prior,s i = true) : count s 45 45 ≤ 19 :=
  Branch21.upper checkedRanks hf selected

theorem selected22 {s : Nat → Bool} (hf : Free s 90)
    (selected : ∀ i∈Single22.prior,s i = true) : count s 45 45 ≤ 17 :=
  Single22.upper checkedRanks hf selected

theorem selected23 {s : Nat → Bool} (hf : Free s 90)
    (selected : ∀ i∈Single23.prior,s i = true) : count s 45 45 ≤ 16 :=
  Single23.upper checkedRanks hf selected

#print axioms checkedRanks
#print axioms upper_of_four_replays
#print axioms selected21
#print axioms selected21Branch
#print axioms selected22
#print axioms selected23
end FourTermInterval.DensitySweep
