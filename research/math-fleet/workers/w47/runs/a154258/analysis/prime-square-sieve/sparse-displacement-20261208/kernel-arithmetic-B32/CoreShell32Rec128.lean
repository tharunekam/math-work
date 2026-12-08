module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences128_128 : Interval (recurrenceTest) 128 144 :=
  interval_of_block 128 16 (by decide +kernel)

theorem recurrences128_144 : Interval (recurrenceTest) 144 160 :=
  interval_of_block 144 16 (by decide +kernel)

theorem recurrences128_160 : Interval (recurrenceTest) 160 176 :=
  interval_of_block 160 16 (by decide +kernel)

theorem recurrences128_176 : Interval (recurrenceTest) 176 192 :=
  interval_of_block 176 16 (by decide +kernel)

theorem recurrences128 : Interval (recurrenceTest) 128 192 :=
  (interval_join (interval_join recurrences128_128 recurrences128_144) (interval_join recurrences128_160 recurrences128_176))

end A154258.CoreShell32
