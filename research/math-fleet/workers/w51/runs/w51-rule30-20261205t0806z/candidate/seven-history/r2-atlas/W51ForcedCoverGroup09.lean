import W51ForcedCoverRange

namespace W51.ForcedCoverGroup09
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 2304 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 2320 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 2336 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 2352 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 2368 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 2384 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 2400 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 2416 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 2432 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 2448 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 2464 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 2480 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 2496 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 2512 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 2528 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 2544 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 2304 256 :=
  (W51.ForcedCoverRange.append 2304 128 128
      (W51.ForcedCoverRange.append 2304 64 64
      (W51.ForcedCoverRange.append 2304 32 32
      (W51.ForcedCoverRange.append 2304 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 2336 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 2368 32 32
      (W51.ForcedCoverRange.append 2368 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 2400 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 2432 64 64
      (W51.ForcedCoverRange.append 2432 32 32
      (W51.ForcedCoverRange.append 2432 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 2464 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 2496 32 32
      (W51.ForcedCoverRange.append 2496 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 2528 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup09
