module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3364 : FrontierSearch.empty block deadline 6 15 (3364::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3364::reversedPrefix) [3773,3820,3939,4228,4436,4473,4475,4479,4481,4502,4517,4529,4543,4565,4606,4676,4710,4719,4727,4732,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3376 : FrontierSearch.empty block deadline 6 15 (3376::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3376::reversedPrefix) [3785,4240,4485,4487,4491,4493,4514,4529,4541,4555,4558,4618,4688,4708,4713,4722,4727,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3381 : FrontierSearch.empty block deadline 6 15 (3381::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3381::reversedPrefix) [3790,3956,4245,4490,4492,4498,4519,4560,4563,4623,4713,4718,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3385 : FrontierSearch.empty block deadline 6 15 (3385::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3385::reversedPrefix) [3841,3895,3960,4017,4249,4457,4494,4496,4500,4502,4523,4538,4550,4564,4567,4586,4627,4717,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3386 : FrontierSearch.empty block deadline 6 15 (3386::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3386::reversedPrefix) [3795,3842,3961,4250,4458,4495,4497,4501,4503,4524,4539,4565,4587,4628,4718,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3388 : FrontierSearch.empty block deadline 6 15 (3388::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3388::reversedPrefix) [3797,3898,3963,4020,4252,4460,4497,4499,4505,4526,4541,4553,4570,4630,4700,4720,4725,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3388
