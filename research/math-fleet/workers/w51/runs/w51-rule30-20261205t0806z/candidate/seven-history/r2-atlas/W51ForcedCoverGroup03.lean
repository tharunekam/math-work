import W51ForcedCoverRange

namespace W51.ForcedCoverGroup03
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 768 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 784 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 800 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 816 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 832 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 848 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 864 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 880 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 896 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 912 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 928 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 944 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 960 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 976 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 992 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 1008 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 768 256 :=
  (W51.ForcedCoverRange.append 768 128 128
      (W51.ForcedCoverRange.append 768 64 64
      (W51.ForcedCoverRange.append 768 32 32
      (W51.ForcedCoverRange.append 768 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 800 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 832 32 32
      (W51.ForcedCoverRange.append 832 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 864 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 896 64 64
      (W51.ForcedCoverRange.append 896 32 32
      (W51.ForcedCoverRange.append 896 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 928 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 960 32 32
      (W51.ForcedCoverRange.append 960 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 992 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup03
