import W51ForcedCoverRange

namespace W51.ForcedCoverGroup07
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 1792 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 1808 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 1824 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 1840 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 1856 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 1872 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 1888 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 1904 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 1920 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 1936 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 1952 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 1968 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 1984 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 2000 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 2016 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 2032 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 1792 256 :=
  (W51.ForcedCoverRange.append 1792 128 128
      (W51.ForcedCoverRange.append 1792 64 64
      (W51.ForcedCoverRange.append 1792 32 32
      (W51.ForcedCoverRange.append 1792 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 1824 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 1856 32 32
      (W51.ForcedCoverRange.append 1856 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 1888 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 1920 64 64
      (W51.ForcedCoverRange.append 1920 32 32
      (W51.ForcedCoverRange.append 1920 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 1952 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 1984 32 32
      (W51.ForcedCoverRange.append 1984 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 2016 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup07
