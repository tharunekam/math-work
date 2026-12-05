module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3277 : FrontierSearch.empty block deadline 6 15 (3277::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3277::reversedPrefix) [3686,3733,3909,4141,4349,4386,4388,4392,4415,4430,4456,4459,4478,4609,4628,4632,4637,4640,4645,4654,4682,4684,4687,4702,4725,4730,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3289 : FrontierSearch.empty block deadline 6 15 (3289::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3289::reversedPrefix) [3698,3799,3921,4038,4153,4361,4404,4406,4442,4454,4468,4471,4490,4531,4601,4621,4626,4635,4640,4644,4649,4652,4658,4666,4699,4705,4709,4714,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3292 : FrontierSearch.empty block deadline 6 15 (3292::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3292::reversedPrefix) [3701,3748,3802,3867,3924,4041,4364,4401,4407,4409,4430,4445,4457,4471,4474,4493,4604,4624,4638,4643,4647,4652,4655,4661,4669,4699,4702,4712,4717,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3313 : FrontierSearch.empty block deadline 6 15 (3313::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3313::reversedPrefix) [3722,3769,3823,3888,3945,4062,4385,4422,4430,4451,4466,4478,4492,4495,4555,4625,4645,4664,4673,4676,4681,4682,4718,4720,4723,4729,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3313
