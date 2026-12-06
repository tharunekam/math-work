import W51ForcedCoverRange

namespace W51.ForcedCoverGroup05
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 1280 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 1296 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 1312 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 1328 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 1344 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 1360 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 1376 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 1392 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 1408 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 1424 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 1440 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 1456 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 1472 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 1488 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 1504 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 1520 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 1280 256 :=
  (W51.ForcedCoverRange.append 1280 128 128
      (W51.ForcedCoverRange.append 1280 64 64
      (W51.ForcedCoverRange.append 1280 32 32
      (W51.ForcedCoverRange.append 1280 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 1312 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 1344 32 32
      (W51.ForcedCoverRange.append 1344 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 1376 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 1408 64 64
      (W51.ForcedCoverRange.append 1408 32 32
      (W51.ForcedCoverRange.append 1408 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 1440 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 1472 32 32
      (W51.ForcedCoverRange.append 1472 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 1504 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup05
