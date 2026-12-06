import W51ForcedCoverRange

namespace W51.ForcedCoverGroup08
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 2048 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 2064 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 2080 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 2096 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 2112 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 2128 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 2144 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 2160 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 2176 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 2192 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 2208 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 2224 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 2240 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 2256 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 2272 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 2288 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 2048 256 :=
  (W51.ForcedCoverRange.append 2048 128 128
      (W51.ForcedCoverRange.append 2048 64 64
      (W51.ForcedCoverRange.append 2048 32 32
      (W51.ForcedCoverRange.append 2048 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 2080 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 2112 32 32
      (W51.ForcedCoverRange.append 2112 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 2144 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 2176 64 64
      (W51.ForcedCoverRange.append 2176 32 32
      (W51.ForcedCoverRange.append 2176 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 2208 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 2240 32 32
      (W51.ForcedCoverRange.append 2240 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 2272 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup08
