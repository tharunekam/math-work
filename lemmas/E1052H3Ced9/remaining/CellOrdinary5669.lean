import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5669
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[92]? = some 5669 ∧
    ordinaryCells[92]? = some 0x27efd57f7ab7adc07aeefbdfdb40063b5d7bb476f6efbefabbb5edfdff7fdbefbebead67b1eda31d1fbb137de3feb68df7bbdf41e3a0c6fbb07a37dd89bef5f56f7df7ef5ff7fdff6add6ed1ff7fffd775f568dbdbdebbbc1fb47d7adfdedf6fbdf568df6dadf6ddb5d5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5669 0x27efd57f7ab7adc07aeefbdfdb40063b5d7bb476f6efbefabbb5edfdff7fdbefbebead67b1eda31d1fbb137de3feb68df7bbdf41e3a0c6fbb07a37dd89bef5f56f7df7ef5ff7fdff6add6ed1ff7fffd775f568dbdbdebbbc1fb47d7adfdedf6fbdf568df6dadf6ddb5d5b2f = true := by decide +kernel

theorem closed : (searchMode 5669 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5669
