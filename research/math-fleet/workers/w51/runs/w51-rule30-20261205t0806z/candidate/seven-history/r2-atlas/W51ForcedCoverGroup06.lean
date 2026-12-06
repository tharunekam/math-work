import W51ForcedCoverRange

namespace W51.ForcedCoverGroup06
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 1536 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 1552 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 1568 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 1584 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 1600 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 1616 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 1632 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 1648 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 1664 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 1680 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 1696 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 1712 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 1728 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 1744 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 1760 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 1776 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 1536 256 :=
  (W51.ForcedCoverRange.append 1536 128 128
      (W51.ForcedCoverRange.append 1536 64 64
      (W51.ForcedCoverRange.append 1536 32 32
      (W51.ForcedCoverRange.append 1536 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 1568 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 1600 32 32
      (W51.ForcedCoverRange.append 1600 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 1632 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 1664 64 64
      (W51.ForcedCoverRange.append 1664 32 32
      (W51.ForcedCoverRange.append 1664 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 1696 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 1728 32 32
      (W51.ForcedCoverRange.append 1728 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 1760 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup06
