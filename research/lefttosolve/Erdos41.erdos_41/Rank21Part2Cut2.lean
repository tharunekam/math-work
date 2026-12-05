module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3327 : FrontierSearch.empty block deadline 6 15 (3327::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3327::reversedPrefix) [3902,3959,4191,4436,4438,4442,4444,4465,4480,4492,4506,4509,4528,4569,4639,4664,4673,4682,4687,4704,4732,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3330 : FrontierSearch.empty block deadline 6 15 (3330::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3330::reversedPrefix) [3905,3962,4079,4194,4441,4445,4447,4468,4483,4495,4509,4512,4531,4642,4662,4667,4676,4681,4685,4699,4707]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3335 : FrontierSearch.empty block deadline 6 15 (3335::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3335::reversedPrefix) [3791,3967,4199,4407,4444,4450,4452,4473,4488,4500,4514,4517,4536,4647,4667,4681,4686,4695,4703,4704]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3343 : FrontierSearch.empty block deadline 6 15 (3343::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3343::reversedPrefix) [3752,3799,3918,4207,4415,4452,4454,4458,4460,4481,4496,4522,4525,4544,4585,4655,4675,4680,4689,4706,4711,4712,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3346 : FrontierSearch.empty block deadline 6 15 (3346::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3346::reversedPrefix) [3755,3802,3921,3978,4095,4210,4418,4455,4457,4461,4463,4484,4499,4511,4525,4528,4547,4588,4658,4683,4692,4701,4714,4715,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3347 : FrontierSearch.empty block deadline 6 15 (3347::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3347::reversedPrefix) [3922,3979,4211,4419,4456,4458,4462,4464,4500,4512,4526,4529,4548,4679,4702,4707,4710,4715,4716,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3350 : FrontierSearch.empty block deadline 6 15 (3350::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3350::reversedPrefix) [3982,4099,4214,4459,4461,4465,4467,4488,4503,4515,4529,4551,4662,4682,4701,4705,4710,4713,4718,4719,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3350
