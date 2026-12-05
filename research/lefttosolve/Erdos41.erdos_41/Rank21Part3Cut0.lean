module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3389 : FrontierSearch.empty block deadline 6 15 (3389::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3389::reversedPrefix) [3798,3964,4021,4253,4498,4504,4506,4527,4542,4554,4590,4631,4701,4721,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3403 : FrontierSearch.empty block deadline 6 15 (3403::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3403::reversedPrefix) [3812,3913,3978,4514,4518,4520,4541,4556,4582,4604,4645,4715]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3410 : FrontierSearch.empty block deadline 6 15 (3410::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3410::reversedPrefix) [3819,3920,3985,4042,4274,4482,4519,4521,4525,4527,4548,4563,4575,4592,4652,4722]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3411 : FrontierSearch.empty block deadline 6 15 (3411::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3411::reversedPrefix) [3820,3867,3921,3986,4043,4483,4520,4526,4564,4576,4590,4593,4612,4653,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3412 : FrontierSearch.empty block deadline 6 15 (3412::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3412::reversedPrefix) [3821,3922,4161,4276,4484,4523,4529,4550,4565,4591,4594,4613,4654,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3413 : FrontierSearch.empty block deadline 6 15 (3413::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3413::reversedPrefix) [3923,3988,4045,4162,4485,4524,4528,4530,4551,4566,4578,4592,4595,4655,4725]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3417 : FrontierSearch.empty block deadline 6 15 (3417::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3417::reversedPrefix) [3826,3873,3927,3992,4049,4166,4281,4526,4528,4555,4570,4596,4599,4618,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3420 : FrontierSearch.empty block deadline 6 15 (3420::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3420::reversedPrefix) [3876,3995,4169,4492,4529,4535,4558,4573,4585,4599,4602,4621]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3420
