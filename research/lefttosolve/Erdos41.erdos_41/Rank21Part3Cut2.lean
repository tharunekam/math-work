module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3455 : FrontierSearch.empty block deadline 6 15 (3455::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3455::reversedPrefix) [3911,3965,4204,4319,4527,4564,4566,4570,4608,4620]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3456 : FrontierSearch.empty block deadline 6 15 (3456::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3456::reversedPrefix) [3966,4031,4088,4205,4528,4565,4567,4573,4594,4621,4635,4638,4657]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3457 : FrontierSearch.empty block deadline 6 15 (3457::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3457::reversedPrefix) [3913,3967,4206,4529,4566,4574,4595,4639,4658,4699]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3458 : FrontierSearch.empty block deadline 6 15 (3458::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3458::reversedPrefix) [3914,3968,4090,4207,4530,4567,4569,4573,4575,4596,4623,4637,4640,4700]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3462 : FrontierSearch.empty block deadline 6 15 (3462::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3462::reversedPrefix) [3972,4037,4094,4211,4326,4573,4579,4600,4641,4644,4663,4704]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3463 : FrontierSearch.empty block deadline 6 15 (3463::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3463::reversedPrefix) [3872,3919,4038,4095,4212,4327,4535,4574,4578,4580,4601,4616,4628,4642,4645,4664]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3464 : FrontierSearch.empty block deadline 6 15 (3464::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3464::reversedPrefix) [3873,3920,3974,4213,4328,4536,4573,4575,4579,4581,4602,4617,4629,4643,4665,4706]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3478 : FrontierSearch.empty block deadline 6 15 (3478::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3478::reversedPrefix) [3934,3988,4053,4110,4227,4550,4587,4595,4616,4631,4643,4657,4679,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3479 : FrontierSearch.empty block deadline 6 15 (3479::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3479::reversedPrefix) [3888,3935,3989,4054,4111,4228,4343,4551,4588,4590,4594,4596,4617,4632,4644,4721]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3484 : FrontierSearch.empty block deadline 6 15 (3484::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3484::reversedPrefix) [3940,4059,4116,4233,4348,4556,4593,4595,4599,4601,4649,4663,4666,4685,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3484
