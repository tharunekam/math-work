module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences448_448 : Interval (recurrenceTest) 448 464 :=
  interval_of_block 448 16 (by decide +kernel)

theorem recurrences448_464 : Interval (recurrenceTest) 464 480 :=
  interval_of_block 464 16 (by decide +kernel)

theorem recurrences448_480 : Interval (recurrenceTest) 480 496 :=
  interval_of_block 480 16 (by decide +kernel)

theorem recurrences448_496 : Interval (recurrenceTest) 496 512 :=
  interval_of_block 496 16 (by decide +kernel)

theorem recurrences448 : Interval (recurrenceTest) 448 512 :=
  (interval_join (interval_join recurrences448_448 recurrences448_464) (interval_join recurrences448_480 recurrences448_496))

end A154258.CoreShell32
