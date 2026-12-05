module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_2926_3436 : FrontierSearch.empty block deadline 5 16 (3436::2926::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3436::2926::reversedPrefix) [4508,4748,4805,4852,4861,4895,4934,5133,5139,5232,5246,5258,5287,5299,5315,5322,5325,5348,5362,5397,5403,5405,5407,5413,5466,5525,5608,5621,5649,5660,5666,5667]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_2926_3501 : FrontierSearch.empty block deadline 5 16 (3501::2926::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3501::2926::reversedPrefix) [4838,4852,4869,4921,5076,5172,5196,5232,5245,5248,5271,5297,5299,5346,5355,5364,5400,5413,5517,5521,5554,5560,5572,5618,5649,5651,5656]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_2926 : FrontierSearch.empty block deadline 6 15 (2926::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2926::reversedPrefix) [3335,3436,3501,3675,4037,4041,4043,4064,4079,4105,4127,4168,4238,4258,4294,4295,4333,4336,4351,4385,4418,4419,4483,4501,4506,4508,4527,4539,4544,4565,4569,4587,4594,4597,4606,4621,4623,4624,4629,4631,4649,4651,4652,4657,4667,4669,4670,4673,4687,4695,4703,4710,4718,4722,4724,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_2926_3436
    next => exact part_2926_3501
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_2926
