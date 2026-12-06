import W51ForcedCoverRange

namespace W51.ForcedCoverGroup01
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 256 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 272 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 288 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 304 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 320 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 336 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 352 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 368 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 384 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 400 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 416 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 432 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 448 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 464 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 480 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 496 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 256 256 :=
  (W51.ForcedCoverRange.append 256 128 128
      (W51.ForcedCoverRange.append 256 64 64
      (W51.ForcedCoverRange.append 256 32 32
      (W51.ForcedCoverRange.append 256 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 288 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 320 32 32
      (W51.ForcedCoverRange.append 320 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 352 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 384 64 64
      (W51.ForcedCoverRange.append 384 32 32
      (W51.ForcedCoverRange.append 384 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 416 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 448 32 32
      (W51.ForcedCoverRange.append 448 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 480 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup01
