import W51ForcedCoverRange

namespace W51.ForcedCoverGroup13
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 3328 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 3344 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 3360 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 3376 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 3392 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 3408 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 3424 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 3440 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 3456 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 3472 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 3488 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 3504 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 3520 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 3536 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 3552 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 3568 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 3328 256 :=
  (W51.ForcedCoverRange.append 3328 128 128
      (W51.ForcedCoverRange.append 3328 64 64
      (W51.ForcedCoverRange.append 3328 32 32
      (W51.ForcedCoverRange.append 3328 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 3360 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 3392 32 32
      (W51.ForcedCoverRange.append 3392 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 3424 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 3456 64 64
      (W51.ForcedCoverRange.append 3456 32 32
      (W51.ForcedCoverRange.append 3456 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 3488 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 3520 32 32
      (W51.ForcedCoverRange.append 3520 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 3552 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup13
