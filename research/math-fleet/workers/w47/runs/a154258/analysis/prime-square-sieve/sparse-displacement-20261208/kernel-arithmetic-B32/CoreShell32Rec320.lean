module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences320_320 : Interval (recurrenceTest) 320 336 :=
  interval_of_block 320 16 (by decide +kernel)

theorem recurrences320_336 : Interval (recurrenceTest) 336 352 :=
  interval_of_block 336 16 (by decide +kernel)

theorem recurrences320_352 : Interval (recurrenceTest) 352 368 :=
  interval_of_block 352 16 (by decide +kernel)

theorem recurrences320_368 : Interval (recurrenceTest) 368 384 :=
  interval_of_block 368 16 (by decide +kernel)

theorem recurrences320 : Interval (recurrenceTest) 320 384 :=
  (interval_join (interval_join recurrences320_320 recurrences320_336) (interval_join recurrences320_352 recurrences320_368))

end A154258.CoreShell32
