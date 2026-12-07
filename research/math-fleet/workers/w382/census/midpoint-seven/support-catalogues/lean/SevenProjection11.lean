import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers3512 (parent : Alternatives 3480 21 words3480) :
    Alternatives 3512 21 [7085136069559, 7562951181239, 7981875861223, 11547887028027, 12647431165499, 12656013481703, 14855319176119, 15946798388893, 15958574126006, 15958842540983, 15958842544823, 15958842545063, 15958842545078] := by
  have table : words3480.filter (fun w => compatible w 3512) = [7085136069559, 7562951181239, 7981875861223, 11547887028027, 12647431165499, 12656013481703, 14855319176119, 15946798388893, 15958574126006, 15958842540983, 15958842544823, 15958842545063, 15958842545078] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3523 (parent : Alternatives 3267 21 words3267) :
    Alternatives 3523 21 [14573321107687] := by
  have table : words3267.filter (fun w => compatible w 3523) = [14573321107687] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3525 (parent : Alternatives 3397 21 words3397) :
    Alternatives 3525 21 [19134499043511, 23143589156583, 24221166130102, 24760975169255, 24760975693469, 25292756227815, 25311167164635, 25359339754407] := by
  have table : words3397.filter (fun w => compatible w 3525) = [19134499043511, 23143589156583, 24221166130102, 24760975169255, 24760975693469, 25292756227815, 25311167164635, 25359339754407] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3526 (parent : Alternatives 3270 21 words3270) :
    Alternatives 3526 21 [22022143405335, 22313865290203] := by
  have table : words3270.filter (fun w => compatible w 3526) = [22022143405335, 22313865290203] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3529 (parent : Alternatives 2505 21 words2505) :
    Alternatives 3529 21 [12107081929399, 12107097658039] := by
  have table : words2505.filter (fun w => compatible w 3529) = [12107081929399, 12107097658039] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3530 (parent : Alternatives 3274 21 words3274) :
    Alternatives 3530 21 [10457830249117, 13251143828407, 13352742972875] := by
  have table : words3274.filter (fun w => compatible w 3530) = [10457830249117, 13251143828407, 13352742972875] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3532 (parent : Alternatives 3276 21 words3276) :
    Alternatives 3532 21 [] := by
  have table : words3276.filter (fun w => compatible w 3532) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3607 (parent : Alternatives 3591 21 words3591) :
    Alternatives 3607 21 [] := by
  have table : words3591.filter (fun w => compatible w 3607) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3611 (parent : Alternatives 2587 21 words2587) :
    Alternatives 3611 21 [] := by
  have table : words2587.filter (fun w => compatible w 3611) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3613 (parent : Alternatives 2589 21 words2589) :
    Alternatives 3613 21 [22138907014567] := by
  have table : words2589.filter (fun w => compatible w 3613) = [22138907014567] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3623 (parent : Alternatives 3591 21 words3591) :
    Alternatives 3623 21 [] := by
  have table : words3591.filter (fun w => compatible w 3623) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3627 (parent : Alternatives 3626 21 words3626) :
    Alternatives 3627 21 [] := by
  have table : words3626.filter (fun w => compatible w 3627) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3629 (parent : Alternatives 3621 21 words3621) :
    Alternatives 3629 21 [13610162075047, 22138907014567, 26573927405213, 26587794336217, 26587794598353] := by
  have table : words3621.filter (fun w => compatible w 3629) = [13610162075047, 22138907014567, 26573927405213, 26587794336217, 26587794598353] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3630 (parent : Alternatives 3626 21 words3626) :
    Alternatives 3630 21 [] := by
  have table : words3626.filter (fun w => compatible w 3630) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3635 (parent : Alternatives 3633 21 words3633) :
    Alternatives 3635 21 [] := by
  have table : words3633.filter (fun w => compatible w 3635) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3637 (parent : Alternatives 3621 21 words3621) :
    Alternatives 3637 21 [22138907014567] := by
  have table : words3621.filter (fun w => compatible w 3637) = [22138907014567] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
