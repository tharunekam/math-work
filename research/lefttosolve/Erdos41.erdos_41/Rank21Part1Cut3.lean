module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3222 : FrontierSearch.empty block deadline 6 15 (3222::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3222::reversedPrefix) [3732,3797,3971,4086,4294,4331,4337,4339,4375,4401,4423,4464,4554,4559,4573,4585,4590,4591,4599,4629,4638,4642,4647,4670,4675,4681,4714,4715,4720,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3234 : FrontierSearch.empty block deadline 6 15 (3234::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3234::reversedPrefix) [3809,3983,4306,4349,4351,4413,4416,4435,4476,4566,4585,4594,4597,4639,4641,4644,4650,4654,4682,4687,4726,4727,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3240 : FrontierSearch.empty block deadline 6 15 (3240::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3240::reversedPrefix) [3696,3750,3872,3989,4104,4312,4349,4351,4357,4378,4393,4405,4419,4422,4441,4482,4552,4586,4591,4595,4600,4603,4608,4609,4617,4650,4665,4674,4688,4699,4732,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3246 : FrontierSearch.empty block deadline 6 15 (3246::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3246::reversedPrefix) [3702,3821,3878,3995,4110,4318,4355,4357,4361,4363,4411,4447,4558,4578,4583,4592,4597,4601,4606,4609,4623,4651,4662,4666,4699,4702,4705]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3246
