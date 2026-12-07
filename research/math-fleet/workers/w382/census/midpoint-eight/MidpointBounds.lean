import MidpointCore951
import MidpointCore1851
import MidpointCore1902
import MidpointCore2875
import MidpointCore2931
import MidpointCore2967
import MidpointCore3387
import MidpointCore3435
import MidpointCore3513
import MidpointCore3527
import MidpointCore3531
import MidpointCore3534
import MidpointCore3643
import MidpointCore3694
import MidpointCore3702
import MidpointCore3741
import MidpointCore3790
import MidpointCore3804
import MidpointClass

namespace Erdos142Interval90.MidpointEight
open FourTermInterval Erdos142Interval90.CentralFibre

theorem assemble
    (cover951 : Alternatives 951 20 [1244928444270])
    (cut1767 : ∀ t : Nat → Bool, Free t 90 → RightContains t 1767 → count t 0 45 ≤ 19)
    (cut1847 : ∀ t : Nat → Bool, Free t 90 → RightContains t 1847 → count t 0 45 ≤ 19)
    (cover1851 : Alternatives 1851 20 [8858169469165])
    (cut1895 : ∀ t : Nat → Bool, Free t 90 → RightContains t 1895 → count t 0 45 ≤ 19)
    (cover1902 : Alternatives 1902 20 [393393399579, 594488549815, 2489856888540, 2888068846263])
    (cut2523 : ∀ t : Nat → Bool, Free t 90 → RightContains t 2523 → count t 0 45 ≤ 19)
    (cover2875 : Alternatives 2875 20 [9390778565559])
    (cover2931 : Alternatives 2931 20 [17640399688347, 17649805388571, 17709001700051, 18703299714285, 18707652864183, 18723608014139, 18723608046906, 18833748450395, 18842137101773, 18842401342925, 18842405471693, 18842405536205, 18844613680365])
    (cover2967 : Alternatives 2967 20 [5503702336439])
    (cut2971 : ∀ t : Nat → Bool, Free t 90 → RightContains t 2971 → count t 0 45 ≤ 19)
    (cut2973 : ∀ t : Nat → Bool, Free t 90 → RightContains t 2973 → count t 0 45 ≤ 19)
    (cut3303 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3303 → count t 0 45 ≤ 19)
    (cut3309 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3309 → count t 0 45 ≤ 19)
    (cover3387 : Alternatives 3387 20 [9348863772475, 13201079185767, 13208874673463, 13208874673467, 13208874673965, 13216610527707, 13280499370167, 13286670133479])
    (cover3435 : Alternatives 3435 20 [9348863772475, 9572547910301])
    (cut3485 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3485 → count t 0 45 ≤ 19)
    (cover3513 : Alternatives 3513 20 [630119056311, 630135767991, 630135833271, 630135833526, 4473863201207, 4695391254983, 8812048475061, 8812048605621, 8855035604427, 8923264506423, 8923268570203, 8923268573415, 9348863772475, 9361804023453, 9425675207607, 9425691919287, 9425691984567, 9425691984822, 13201079185767, 13202117211246, 13202117211254, 13208754324407, 13269419352503, 13273835623095])
    (cover3527 : Alternatives 3527 20 [5777228085479, 6081895663335])
    (cover3531 : Alternatives 3531 20 [9348863772475, 9417582200631, 9899593506029])
    (cut3533 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3533 → count t 0 45 ≤ 19)
    (cover3534 : Alternatives 3534 20 [4429957360919, 4719565321757, 4791472270791, 4791472368091, 4791472368955, 4791472369003, 4791472369099, 4791472398811, 4791472399819, 6081895663335])
    (cut3639 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3639 → count t 0 45 ≤ 19)
    (cover3643 : Alternatives 3643 20 [10998131214139])
    (cut3687 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3687 → count t 0 45 ≤ 19)
    (cover3694 : Alternatives 3694 20 [393393399579])
    (cut3699 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3699 → count t 0 45 ≤ 19)
    (cover3702 : Alternatives 3702 20 [1895693502267, 1895693504059, 17624096430651, 17640420661911, 17641368508061, 17654136291803, 17654303741597, 17654303744919, 17654303745815, 17654304269127, 17656006896083, 17701078802907, 17701078806747, 17701078806987, 17701082869979, 17710736029485, 17716338938330, 17717680264103, 17719827682215, 17719827722981, 17719827723109, 17719827723173, 17719827739557, 17719827747749, 18699541698779, 18699675384027, 18732252584507, 18732255156851, 18747779769245, 18885548005947])
    (cover3741 : Alternatives 3741 20 [6604437849015])
    (cut3783 : ∀ t : Nat → Bool, Free t 90 → RightContains t 3783 → count t 0 45 ≤ 19)
    (cover3790 : Alternatives 3790 20 [4429957360919, 4722753940795])
    (cover3804 : Alternatives 3804 20 [315067916763, 454645828503, 488779049435, 786786799158, 1137849369271, 1137849369319, 1188977099630, 1206501737191, 1206567797431, 1206568780519, 1206568845991, 1223731807143, 1344006082205, 1344006090297, 2453590271291, 3437641194039, 4697043777773, 4697043810413, 4979713777080, 5776137661901, 5776137692526, 6878576558555, 6878625972699, 6879775435227, 6879909644763, 7974789800411, 7974992095707, 7975126305243])
    {s : Nat → Bool} (free : Free s 90) (left : 20 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) : count s 45 12 ≤ 7 := by
  apply seven_of_exclusions ?_ free left right
  intro c member t legal back hl hr
  simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C951.excluded cover951 legal back hl hr
  · have limited := cut1767 t legal back
    omega
  · have limited := cut1847 t legal back
    omega
  · exact C1851.excluded cover1851 legal back hl hr
  · have limited := cut1895 t legal back
    omega
  · exact C1902.excluded cover1902 legal back hl hr
  · have limited := cut2523 t legal back
    omega
  · exact C2875.excluded cover2875 legal back hl hr
  · exact C2931.excluded cover2931 legal back hl hr
  · exact C2967.excluded cover2967 legal back hl hr
  · have limited := cut2971 t legal back
    omega
  · have limited := cut2973 t legal back
    omega
  · have limited := cut3303 t legal back
    omega
  · have limited := cut3309 t legal back
    omega
  · exact C3387.excluded cover3387 legal back hl hr
  · exact C3435.excluded cover3435 legal back hl hr
  · have limited := cut3485 t legal back
    omega
  · exact C3513.excluded cover3513 legal back hl hr
  · exact C3527.excluded cover3527 legal back hl hr
  · exact C3531.excluded cover3531 legal back hl hr
  · have limited := cut3533 t legal back
    omega
  · exact C3534.excluded cover3534 legal back hl hr
  · have limited := cut3639 t legal back
    omega
  · exact C3643.excluded cover3643 legal back hl hr
  · have limited := cut3687 t legal back
    omega
  · exact C3694.excluded cover3694 legal back hl hr
  · have limited := cut3699 t legal back
    omega
  · exact C3702.excluded cover3702 legal back hl hr
  · exact C3741.excluded cover3741 legal back hl hr
  · have limited := cut3783 t legal back
    omega
  · exact C3790.excluded cover3790 legal back hl hr
  · exact C3804.excluded cover3804 legal back hl hr

#print axioms assemble
end Erdos142Interval90.MidpointEight
