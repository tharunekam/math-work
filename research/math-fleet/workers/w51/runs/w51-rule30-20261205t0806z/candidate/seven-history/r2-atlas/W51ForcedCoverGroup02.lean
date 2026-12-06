import W51ForcedCoverRange

namespace W51.ForcedCoverGroup02
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 512 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 528 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 544 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 560 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 576 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 592 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 608 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 624 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 640 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 656 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 672 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 688 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 704 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 720 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 736 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 752 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 512 256 :=
  (W51.ForcedCoverRange.append 512 128 128
      (W51.ForcedCoverRange.append 512 64 64
      (W51.ForcedCoverRange.append 512 32 32
      (W51.ForcedCoverRange.append 512 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 544 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 576 32 32
      (W51.ForcedCoverRange.append 576 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 608 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 640 64 64
      (W51.ForcedCoverRange.append 640 32 32
      (W51.ForcedCoverRange.append 640 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 672 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 704 32 32
      (W51.ForcedCoverRange.append 704 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 736 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup02
