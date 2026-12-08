module
prelude
public import CoreShell32Intervals

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

theorem recurrences192_192 : Interval (recurrenceTest) 192 208 :=
  interval_of_block 192 16 (by decide +kernel)

theorem recurrences192_208 : Interval (recurrenceTest) 208 224 :=
  interval_of_block 208 16 (by decide +kernel)

theorem recurrences192_224 : Interval (recurrenceTest) 224 240 :=
  interval_of_block 224 16 (by decide +kernel)

theorem recurrences192_240 : Interval (recurrenceTest) 240 256 :=
  interval_of_block 240 16 (by decide +kernel)

theorem recurrences192 : Interval (recurrenceTest) 192 256 :=
  (interval_join (interval_join recurrences192_192 recurrences192_208) (interval_join recurrences192_224 recurrences192_240))

end A154258.CoreShell32
