import MidpointBilateral
import MidpointExcluded951
import CentralRef1767Physical
import CentralRef1847Physical
import MidpointExcluded1851
import CentralRef1895Physical
import MidpointExcluded1902
import CentralRef2523Physical
import MidpointExcluded2875
import MidpointExcluded2931
import MidpointExcluded2967
import CentralRef2971Physical
import CentralRef2973Physical
import CentralRef3303Physical
import CentralRef3309Physical
import MidpointExcluded3387
import MidpointExcluded3435
import CentralRef3485Physical
import MidpointExcluded3513
import MidpointExcluded3527
import MidpointExcluded3531
import CentralRef3533Physical
import MidpointExcluded3534
import CentralRef3639Physical
import MidpointExcluded3643
import CentralRef3687Physical
import MidpointExcluded3694
import CentralRef3699Physical
import MidpointExcluded3702
import MidpointExcluded3741
import CentralRef3783Physical
import MidpointExcluded3790
import MidpointExcluded3804

namespace Erdos142Interval90.MidpointEight
open FourTermInterval Erdos142Interval90.CentralFibre

theorem right_at_most_seven {s : Nat → Bool} (free : Free s 90) (left : 20 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) : count s 45 12 ≤ 7 := by
  refine seven_of_exclusions ?_ free left right
  intro core member t legal contains hl hr
  simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Proved951.excluded legal contains hl hr
  · have limit := CentralRef1767.excluded legal (mask_contains (by decide) contains)
    omega
  · have limit := CentralRef1847.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved1851.excluded legal contains hl hr
  · have limit := CentralRef1895.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved1902.excluded legal contains hl hr
  · have limit := CentralRef2523.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved2875.excluded legal contains hl hr
  · exact Proved2931.excluded legal contains hl hr
  · exact Proved2967.excluded legal contains hl hr
  · have limit := CentralRef2971.excluded legal (mask_contains (by decide) contains)
    omega
  · have limit := CentralRef2973.excluded legal (mask_contains (by decide) contains)
    omega
  · have limit := CentralRef3303.excluded legal (mask_contains (by decide) contains)
    omega
  · have limit := CentralRef3309.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3387.excluded legal contains hl hr
  · exact Proved3435.excluded legal contains hl hr
  · have limit := CentralRef3485.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3513.excluded legal contains hl hr
  · exact Proved3527.excluded legal contains hl hr
  · exact Proved3531.excluded legal contains hl hr
  · have limit := CentralRef3533.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3534.excluded legal contains hl hr
  · have limit := CentralRef3639.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3643.excluded legal contains hl hr
  · have limit := CentralRef3687.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3694.excluded legal contains hl hr
  · have limit := CentralRef3699.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3702.excluded legal contains hl hr
  · exact Proved3741.excluded legal contains hl hr
  · have limit := CentralRef3783.excluded legal (mask_contains (by decide) contains)
    omega
  · exact Proved3790.excluded legal contains hl hr
  · exact Proved3804.excluded legal contains hl hr

theorem both_at_most_seven {s : Nat → Bool} (free : Free s 90) (left : 20 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) : count s 33 12 ≤ 7 ∧ count s 45 12 ≤ 7 :=
  bilateral_of_right (fun _ => right_at_most_seven) free left right

#print axioms right_at_most_seven
#print axioms both_at_most_seven
end Erdos142Interval90.MidpointEight
