module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3260 : FrontierSearch.empty block deadline 6 15 (3260::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3260::reversedPrefix) [3669,3716,3892,4124,4332,4369,4371,4375,4413,4439,4442,4461,4502,4592,4597,4606,4620,4623,4628,4629,4637,4665,4667,4670,4676,4713,4719]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3261 : FrontierSearch.empty block deadline 6 15 (3261::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3261::reversedPrefix) [3717,3836,4333,4370,4376,4378,4426,4440,4443,4462,4503,4573,4593,4598,4607,4612,4616,4621,4624,4629,4630,4638,4677,4681,4686,4695,4709,4714,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3264 : FrontierSearch.empty block deadline 6 15 (3264::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3264::reversedPrefix) [4336,4373,4375,4379,4381,4443,4465,4506,4576,4596,4601,4610,4619,4624,4627,4632,4633,4641,4669,4674,4680,4684,4712,4717,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3271 : FrontierSearch.empty block deadline 6 15 (3271::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3271::reversedPrefix) [4020,4343,4380,4382,4386,4388,4409,4436,4450,4453,4472,4603,4608,4617,4626,4639,4640,4648,4678,4681,4687,4691,4705,4719,4724,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3274 : FrontierSearch.empty block deadline 6 15 (3274::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3274::reversedPrefix) [3683,3730,3784,3906,4023,4383,4385,4389,4412,4439,4453,4456,4475,4516,4586,4620,4625,4629,4642,4643,4651,4679,4681,4684,4699,4722,4727,4730,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3274
