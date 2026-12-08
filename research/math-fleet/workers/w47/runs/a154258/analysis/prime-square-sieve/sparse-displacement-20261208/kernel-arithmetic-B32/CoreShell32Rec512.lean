module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences512_512 : Interval (recurrenceTest) 512 528 :=
  interval_of_block 512 16 (by decide +kernel)

theorem recurrences512_528 : Interval (recurrenceTest) 528 544 :=
  interval_of_block 528 16 (by decide +kernel)

theorem recurrences512_544 : Interval (recurrenceTest) 544 560 :=
  interval_of_block 544 16 (by decide +kernel)

theorem recurrences512_560 : Interval (recurrenceTest) 560 576 :=
  interval_of_block 560 16 (by decide +kernel)

theorem recurrences512 : Interval (recurrenceTest) 512 576 :=
  (interval_join (interval_join recurrences512_512 recurrences512_528) (interval_join recurrences512_544 recurrences512_560))

end A154258.CoreShell32
