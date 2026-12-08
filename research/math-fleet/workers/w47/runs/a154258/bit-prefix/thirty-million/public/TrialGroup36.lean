module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial36 : List Nat := [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733]
theorem trial_eq36 : divisorPage 36 = trial36 := by decide +kernel
def trial37 : List Nat := [4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861]
theorem trial_eq37 : divisorPage 37 = trial37 := by decide +kernel
def trial38 : List Nat := [4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]
theorem trial_eq38 : divisorPage 38 = trial38 := by decide +kernel
end A154258.SegmentedPrimeCover
