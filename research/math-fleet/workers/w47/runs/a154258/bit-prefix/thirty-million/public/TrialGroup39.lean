module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial39 : List Nat := [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]
theorem trial_eq39 : divisorPage 39 = trial39 := by decide +kernel
def trial40 : List Nat := [5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237]
theorem trial_eq40 : divisorPage 40 = trial40 := by decide +kernel
def trial41 : List Nat := [5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351]
theorem trial_eq41 : divisorPage 41 = trial41 := by decide +kernel
end A154258.SegmentedPrimeCover
