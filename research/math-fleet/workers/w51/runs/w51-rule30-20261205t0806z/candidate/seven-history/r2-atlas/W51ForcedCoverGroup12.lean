import W51ForcedCoverRange

namespace W51.ForcedCoverGroup12
open W51.ForcedCoverRange

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part0 : Window 3072 16 := by
  unfold Window
  decide +kernel

private theorem part1 : Window 3088 16 := by
  unfold Window
  decide +kernel

private theorem part2 : Window 3104 16 := by
  unfold Window
  decide +kernel

private theorem part3 : Window 3120 16 := by
  unfold Window
  decide +kernel

private theorem part4 : Window 3136 16 := by
  unfold Window
  decide +kernel

private theorem part5 : Window 3152 16 := by
  unfold Window
  decide +kernel

private theorem part6 : Window 3168 16 := by
  unfold Window
  decide +kernel

private theorem part7 : Window 3184 16 := by
  unfold Window
  decide +kernel

private theorem part8 : Window 3200 16 := by
  unfold Window
  decide +kernel

private theorem part9 : Window 3216 16 := by
  unfold Window
  decide +kernel

private theorem part10 : Window 3232 16 := by
  unfold Window
  decide +kernel

private theorem part11 : Window 3248 16 := by
  unfold Window
  decide +kernel

private theorem part12 : Window 3264 16 := by
  unfold Window
  decide +kernel

private theorem part13 : Window 3280 16 := by
  unfold Window
  decide +kernel

private theorem part14 : Window 3296 16 := by
  unfold Window
  decide +kernel

private theorem part15 : Window 3312 16 := by
  unfold Window
  decide +kernel

theorem covered : Window 3072 256 :=
  (W51.ForcedCoverRange.append 3072 128 128
      (W51.ForcedCoverRange.append 3072 64 64
      (W51.ForcedCoverRange.append 3072 32 32
      (W51.ForcedCoverRange.append 3072 16 16
      part0
      part1)
      (W51.ForcedCoverRange.append 3104 16 16
      part2
      part3))
      (W51.ForcedCoverRange.append 3136 32 32
      (W51.ForcedCoverRange.append 3136 16 16
      part4
      part5)
      (W51.ForcedCoverRange.append 3168 16 16
      part6
      part7)))
      (W51.ForcedCoverRange.append 3200 64 64
      (W51.ForcedCoverRange.append 3200 32 32
      (W51.ForcedCoverRange.append 3200 16 16
      part8
      part9)
      (W51.ForcedCoverRange.append 3232 16 16
      part10
      part11))
      (W51.ForcedCoverRange.append 3264 32 32
      (W51.ForcedCoverRange.append 3264 16 16
      part12
      part13)
      (W51.ForcedCoverRange.append 3296 16 16
      part14
      part15))))

#print axioms covered
end W51.ForcedCoverGroup12
