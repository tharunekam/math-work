module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3503 : FrontierSearch.empty block deadline 6 15 (3503::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3503::reversedPrefix) [3959,4078,4252,4367,4575,4612,4618,4620,4641,4682,4685,4704]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3509 : FrontierSearch.empty block deadline 6 15 (3509::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3509::reversedPrefix) [3918,3965,4019,4141,4258,4373,4581,4618,4620,4624,4626,4647,4662,4674,4688,4691,4710]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3513 : FrontierSearch.empty block deadline 6 15 (3513::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3513::reversedPrefix) [3922,3969,4023,4088,4145,4262,4585,4624,4628,4630,4651,4666,4678,4714]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3515 : FrontierSearch.empty block deadline 6 15 (3515::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3515::reversedPrefix) [3971,4025,4090,4147,4264,4379,4587,4624,4626,4630,4632,4653,4680,4716]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3522 : FrontierSearch.empty block deadline 6 15 (3522::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3522::reversedPrefix) [3931,3978,4154,4271,4386,4594,4631,4633,4637,4639,4675,4687,4701,4704,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3527 : FrontierSearch.empty block deadline 6 15 (3527::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3527::reversedPrefix) [3936,3983,4037,4102,4276,4599,4636,4638,4642,4644,4665,4680,4692,4706,4709,4728]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3529 : FrontierSearch.empty block deadline 6 15 (3529::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3529::reversedPrefix) [3938,3985,4104,4161,4393,4601,4638,4640,4644,4667,4682,4708,4711,4730]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3530 : FrontierSearch.empty block deadline 6 15 (3530::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3530::reversedPrefix) [3939,3986,4040,4105,4162,4602,4639,4641,4645,4647,4683,4695,4709,4712,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3533 : FrontierSearch.empty block deadline 6 15 (3533::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3533::reversedPrefix) [3942,3989,4043,4165,4282,4605,4642,4644,4648,4650,4686,4712,4715,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3535 : FrontierSearch.empty block deadline 6 15 (3535::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3535::reversedPrefix) [3944,3991,4045,4110,4167,4284,4607,4644,4650,4652,4673,4688,4700,4714,4717]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3540 : FrontierSearch.empty block deadline 6 15 (3540::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3540::reversedPrefix) [4050,4115,4172,4289,4404,4649,4651,4655,4657,4678,4705,4719,4722]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3540
