module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial21 : List Nat := [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]
theorem trial_eq21 : divisorPage 21 = trial21 := by decide +kernel
def trial22 : List Nat := [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939]
theorem trial_eq22 : divisorPage 22 = trial22 := by decide +kernel
def trial23 : List Nat := [2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]
theorem trial_eq23 : divisorPage 23 = trial23 := by decide +kernel
end A154258.SegmentedPrimeCover
