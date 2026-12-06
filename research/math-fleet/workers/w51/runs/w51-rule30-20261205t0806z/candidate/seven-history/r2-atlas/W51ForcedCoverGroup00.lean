import W51ForcedCoverRange

namespace W51.ForcedCoverGroup00
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 0 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 16 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 32 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 48 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 64 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 80 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 96 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 112 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 128 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 144 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 160 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 176 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 192 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 208 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 224 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 240 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 0 256 :=
  (W51.ForcedCoverRange.append 0 128 128
      (W51.ForcedCoverRange.append 0 64 64
      (W51.ForcedCoverRange.append 0 32 32
      (W51.ForcedCoverRange.append 0 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 32 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 64 32 32
      (W51.ForcedCoverRange.append 64 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 96 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 128 64 64
      (W51.ForcedCoverRange.append 128 32 32
      (W51.ForcedCoverRange.append 128 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 160 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 192 32 32
      (W51.ForcedCoverRange.append 192 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 224 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup00
