module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial30 : List Nat := [3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967]
theorem trial_eq30 : divisorPage 30 = trial30 := by decide +kernel
def trial31 : List Nat := [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]
theorem trial_eq31 : divisorPage 31 = trial31 := by decide +kernel
def trial32 : List Nat := [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219]
theorem trial_eq32 : divisorPage 32 = trial32 := by decide +kernel
end A154258.SegmentedPrimeCover
