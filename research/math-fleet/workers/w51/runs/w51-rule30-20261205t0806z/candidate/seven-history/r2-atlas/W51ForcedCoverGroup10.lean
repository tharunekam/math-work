import W51ForcedCoverRange

namespace W51.ForcedCoverGroup10
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 2560 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 2576 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 2592 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 2608 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 2624 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 2640 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 2656 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 2672 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 2688 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 2704 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 2720 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 2736 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 2752 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 2768 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 2784 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 2800 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 2560 256 :=
  (W51.ForcedCoverRange.append 2560 128 128
      (W51.ForcedCoverRange.append 2560 64 64
      (W51.ForcedCoverRange.append 2560 32 32
      (W51.ForcedCoverRange.append 2560 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 2592 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 2624 32 32
      (W51.ForcedCoverRange.append 2624 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 2656 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 2688 64 64
      (W51.ForcedCoverRange.append 2688 32 32
      (W51.ForcedCoverRange.append 2688 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 2720 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 2752 32 32
      (W51.ForcedCoverRange.append 2752 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 2784 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup10
