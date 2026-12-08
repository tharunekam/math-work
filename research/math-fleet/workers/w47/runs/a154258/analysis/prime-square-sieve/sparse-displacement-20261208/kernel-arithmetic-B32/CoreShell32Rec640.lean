module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences640_640 : Interval (recurrenceTest) 640 656 :=
  interval_of_block 640 16 (by decide +kernel)

theorem recurrences640_656 : Interval (recurrenceTest) 656 672 :=
  interval_of_block 656 16 (by decide +kernel)

theorem recurrences640_672 : Interval (recurrenceTest) 672 688 :=
  interval_of_block 672 16 (by decide +kernel)

theorem recurrences640_688 : Interval (recurrenceTest) 688 700 :=
  interval_of_block 688 12 (by decide +kernel)

theorem recurrences640 : Interval (recurrenceTest) 640 700 :=
  (interval_join (interval_join recurrences640_640 recurrences640_656) (interval_join recurrences640_672 recurrences640_688))

end A154258.CoreShell32
