module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences576_576 : Interval (recurrenceTest) 576 592 :=
  interval_of_block 576 16 (by decide +kernel)

theorem recurrences576_592 : Interval (recurrenceTest) 592 608 :=
  interval_of_block 592 16 (by decide +kernel)

theorem recurrences576_608 : Interval (recurrenceTest) 608 624 :=
  interval_of_block 608 16 (by decide +kernel)

theorem recurrences576_624 : Interval (recurrenceTest) 624 640 :=
  interval_of_block 624 16 (by decide +kernel)

theorem recurrences576 : Interval (recurrenceTest) 576 640 :=
  (interval_join (interval_join recurrences576_576 recurrences576_592) (interval_join recurrences576_608 recurrences576_624))

end A154258.CoreShell32
