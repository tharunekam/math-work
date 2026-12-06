import W51ForcedCoverRange

namespace W51.ForcedCoverGroup11
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 2816 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 2832 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 2848 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 2864 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 2880 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 2896 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 2912 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 2928 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 2944 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 2960 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 2976 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 2992 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 3008 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 3024 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 3040 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 3056 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 2816 256 :=
  (W51.ForcedCoverRange.append 2816 128 128
      (W51.ForcedCoverRange.append 2816 64 64
      (W51.ForcedCoverRange.append 2816 32 32
      (W51.ForcedCoverRange.append 2816 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 2848 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 2880 32 32
      (W51.ForcedCoverRange.append 2880 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 2912 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 2944 64 64
      (W51.ForcedCoverRange.append 2944 32 32
      (W51.ForcedCoverRange.append 2944 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 2976 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 3008 32 32
      (W51.ForcedCoverRange.append 3008 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 3040 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup11
