module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial24 : List Nat := [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]
theorem trial_eq24 : divisorPage 24 = trial24 := by decide +kernel
def trial25 : List Nat := [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323]
theorem trial_eq25 : divisorPage 25 = trial25 := by decide +kernel
def trial26 : List Nat := [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449]
theorem trial_eq26 : divisorPage 26 = trial26 := by decide +kernel
end A154258.SegmentedPrimeCover
