module

public import DivisorPages
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
set_option maxRecDepth 32768
def trial33 : List Nat := [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349]
theorem trial_eq33 : divisorPage 33 = trial33 := by decide +kernel
def trial34 : List Nat := [4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]
theorem trial_eq34 : divisorPage 34 = trial34 := by decide +kernel
def trial35 : List Nat := [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]
theorem trial_eq35 : divisorPage 35 = trial35 := by decide +kernel
end A154258.SegmentedPrimeCover
