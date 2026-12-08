module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial6 : List Nat := [769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]
theorem trial_eq6 : divisorPage 6 = trial6 := by decide +kernel
def trial7 : List Nat := [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
theorem trial_eq7 : divisorPage 7 = trial7 := by decide +kernel
def trial8 : List Nat := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151]
theorem trial_eq8 : divisorPage 8 = trial8 := by decide +kernel
end A154258.SegmentedPrimeCover
