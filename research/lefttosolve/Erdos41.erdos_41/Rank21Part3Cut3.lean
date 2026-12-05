module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3485 : FrontierSearch.empty block deadline 6 15 (3485::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3485::reversedPrefix) [3894,3941,3995,4060,4117,4234,4349,4557,4594,4596,4600,4602,4623,4638,4650,4664,4686,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3489 : FrontierSearch.empty block deadline 6 15 (3489::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3489::reversedPrefix) [3898,3945,3999,4064,4238,4561,4598,4600,4604,4606,4627,4642,4654,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3491 : FrontierSearch.empty block deadline 6 15 (3491::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3491::reversedPrefix) [3947,4001,4066,4240,4355,4563,4600,4602,4606,4608,4629,4644,4670,4692,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3500 : FrontierSearch.empty block deadline 6 15 (3500::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3500::reversedPrefix) [3909,3956,4132,4249,4364,4609,4617,4638,4653,4679,4682,4701]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3500
