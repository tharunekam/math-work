import W51ForcedCoverRange

namespace W51.ForcedCoverGroup04
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 1024 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 1040 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 1056 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 1072 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 1088 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 1104 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 1120 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 1136 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 1152 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 1168 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 1184 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 1200 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 1216 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 1232 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 1248 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 1264 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 1024 256 :=
  (W51.ForcedCoverRange.append 1024 128 128
      (W51.ForcedCoverRange.append 1024 64 64
      (W51.ForcedCoverRange.append 1024 32 32
      (W51.ForcedCoverRange.append 1024 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 1056 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 1088 32 32
      (W51.ForcedCoverRange.append 1088 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 1120 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 1152 64 64
      (W51.ForcedCoverRange.append 1152 32 32
      (W51.ForcedCoverRange.append 1152 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 1184 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 1216 32 32
      (W51.ForcedCoverRange.append 1216 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 1248 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup04
