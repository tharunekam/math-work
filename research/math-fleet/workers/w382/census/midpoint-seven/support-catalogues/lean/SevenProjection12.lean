import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers3638 (parent : Alternatives 1590 21 words1590) :
    Alternatives 3638 21 [26437461530269, 26437462038173, 26450396763805, 26452099918291, 26497175892187] := by
  have table : words1590.filter (fun w => compatible w 3638) = [26437461530269, 26437462038173, 26450396763805, 26452099918291, 26497175892187] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3641 (parent : Alternatives 3633 21 words3633) :
    Alternatives 3641 21 [22138907014567, 28629065288155] := by
  have table : words3633.filter (fun w => compatible w 3641) = [22138907014567, 28629065288155] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3642 (parent : Alternatives 3626 21 words3626) :
    Alternatives 3642 21 [] := by
  have table : words3626.filter (fun w => compatible w 3642) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3655 (parent : Alternatives 2631 21 words2631) :
    Alternatives 3655 21 [] := by
  have table : words2631.filter (fun w => compatible w 3655) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3662 (parent : Alternatives 2638 21 words2638) :
    Alternatives 3662 21 [] := by
  have table : words2638.filter (fun w => compatible w 3662) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3667 (parent : Alternatives 3155 21 words3155) :
    Alternatives 3667 21 [] := by
  have table : words3155.filter (fun w => compatible w 3667) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3670 (parent : Alternatives 3668 21 words3668) :
    Alternatives 3670 21 [] := by
  have table : words3668.filter (fun w => compatible w 3670) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3674 (parent : Alternatives 2650 21 words2650) :
    Alternatives 3674 21 [26437461530269, 26443687980317, 26450389134151, 26450396763805, 26506164722119, 26506164722375, 26506164722503, 26506164722567] := by
  have table : words2650.filter (fun w => compatible w 3674) = [26437461530269, 26443687980317, 26450389134151, 26450396763805, 26506164722119, 26506164722375, 26506164722503, 26506164722567] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3676 (parent : Alternatives 3668 21 words3668) :
    Alternatives 3676 21 [1206568846007, 3506546213815, 17716405721659, 17907253961179, 24327691966183, 25427170039527, 25427203592935] := by
  have table : words3668.filter (fun w => compatible w 3676) = [1206568846007, 3506546213815, 17716405721659, 17907253961179, 24327691966183, 25427170039527, 25427203592935] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3683 (parent : Alternatives 1635 21 words1635) :
    Alternatives 3683 21 [] := by
  have table : words1635.filter (fun w => compatible w 3683) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3685 (parent : Alternatives 3621 21 words3621) :
    Alternatives 3685 21 [] := by
  have table : words3621.filter (fun w => compatible w 3685) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3686 (parent : Alternatives 1638 21 words1638) :
    Alternatives 3686 21 [] := by
  have table : words1638.filter (fun w => compatible w 3686) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3690 (parent : Alternatives 3178 21 words3178) :
    Alternatives 3690 21 [] := by
  have table : words3178.filter (fun w => compatible w 3690) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3692 (parent : Alternatives 1644 21 words1644) :
    Alternatives 3692 21 [8145452089783] := by
  have table : words1644.filter (fun w => compatible w 3692) = [8145452089783] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3697 (parent : Alternatives 3633 21 words3633) :
    Alternatives 3697 21 [15412279388635, 15417377582539, 15485560219879, 28628931267223, 28636443135547, 28636443143227, 28636443143707, 28636443143737] := by
  have table : words3633.filter (fun w => compatible w 3697) = [15412279388635, 15417377582539, 15485560219879, 28628931267223, 28636443135547, 28636443143227, 28636443143707, 28636443143737] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3698 (parent : Alternatives 2674 21 words2674) :
    Alternatives 3698 21 [26404234422509, 26437461530269, 26443687980317, 26450396763805] := by
  have table : words2674.filter (fun w => compatible w 3698) = [26404234422509, 26437461530269, 26443687980317, 26450396763805] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
