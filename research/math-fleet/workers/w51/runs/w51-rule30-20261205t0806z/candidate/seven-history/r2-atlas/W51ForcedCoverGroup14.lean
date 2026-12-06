import W51ForcedCoverRange

namespace W51.ForcedCoverGroup14
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 3584 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 3600 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 3616 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 3632 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 3648 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 3664 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 3680 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 3696 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 3712 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 3728 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 3744 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 3760 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 3776 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 3792 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 3808 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 3824 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 3584 256 :=
  (W51.ForcedCoverRange.append 3584 128 128
      (W51.ForcedCoverRange.append 3584 64 64
      (W51.ForcedCoverRange.append 3584 32 32
      (W51.ForcedCoverRange.append 3584 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 3616 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 3648 32 32
      (W51.ForcedCoverRange.append 3648 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 3680 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 3712 64 64
      (W51.ForcedCoverRange.append 3712 32 32
      (W51.ForcedCoverRange.append 3712 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 3744 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 3776 32 32
      (W51.ForcedCoverRange.append 3776 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 3808 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup14
