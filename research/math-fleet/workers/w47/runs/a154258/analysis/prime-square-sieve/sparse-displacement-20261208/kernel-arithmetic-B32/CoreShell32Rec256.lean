module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences256_256 : Interval (recurrenceTest) 256 272 :=
  interval_of_block 256 16 (by decide +kernel)

theorem recurrences256_272 : Interval (recurrenceTest) 272 288 :=
  interval_of_block 272 16 (by decide +kernel)

theorem recurrences256_288 : Interval (recurrenceTest) 288 304 :=
  interval_of_block 288 16 (by decide +kernel)

theorem recurrences256_304 : Interval (recurrenceTest) 304 320 :=
  interval_of_block 304 16 (by decide +kernel)

theorem recurrences256 : Interval (recurrenceTest) 256 320 :=
  (interval_join (interval_join recurrences256_256 recurrences256_272) (interval_join recurrences256_288 recurrences256_304))

end A154258.CoreShell32
