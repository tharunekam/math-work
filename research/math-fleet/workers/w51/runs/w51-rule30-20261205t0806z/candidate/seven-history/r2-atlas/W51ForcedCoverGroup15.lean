import W51ForcedCoverRange

namespace W51.ForcedCoverGroup15
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 3840 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 3856 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 3872 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 3888 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 3904 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 3920 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 3936 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 3952 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 3968 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 3984 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 4000 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 4016 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 4032 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 4048 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 4064 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 4080 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 3840 256 :=
  (W51.ForcedCoverRange.append 3840 128 128
      (W51.ForcedCoverRange.append 3840 64 64
      (W51.ForcedCoverRange.append 3840 32 32
      (W51.ForcedCoverRange.append 3840 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 3872 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 3904 32 32
      (W51.ForcedCoverRange.append 3904 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 3936 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 3968 64 64
      (W51.ForcedCoverRange.append 3968 32 32
      (W51.ForcedCoverRange.append 3968 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 4000 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 4032 32 32
      (W51.ForcedCoverRange.append 4032 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 4064 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup15
