module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences384_384 : Interval (recurrenceTest) 384 400 :=
  interval_of_block 384 16 (by decide +kernel)

theorem recurrences384_400 : Interval (recurrenceTest) 400 416 :=
  interval_of_block 400 16 (by decide +kernel)

theorem recurrences384_416 : Interval (recurrenceTest) 416 432 :=
  interval_of_block 416 16 (by decide +kernel)

theorem recurrences384_432 : Interval (recurrenceTest) 432 448 :=
  interval_of_block 432 16 (by decide +kernel)

theorem recurrences384 : Interval (recurrenceTest) 384 448 :=
  (interval_join (interval_join recurrences384_384 recurrences384_400) (interval_join recurrences384_416 recurrences384_432))

end A154258.CoreShell32
