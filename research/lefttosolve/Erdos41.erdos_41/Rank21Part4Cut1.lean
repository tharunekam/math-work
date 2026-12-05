module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3543 : FrontierSearch.empty block deadline 6 15 (3543::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3543::reversedPrefix) [3952,3999,4053,4175,4292,4407,4652,4654,4658,4681,4708,4722,4725]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3546 : FrontierSearch.empty block deadline 6 15 (3546::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3546::reversedPrefix) [3955,4002,4178,4295,4410,4618,4655,4657,4661,4663,4684,4699,4711,4725,4728]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3547 : FrontierSearch.empty block deadline 6 15 (3547::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3547::reversedPrefix) [3956,4057,4296,4411,4619,4658,4662,4664,4685,4700,4712,4726,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3558 : FrontierSearch.empty block deadline 6 15 (3558::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3558::reversedPrefix) [3967,4014,4068,4190,4307,4422,4630,4667,4673,4675,4711,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3561 : FrontierSearch.empty block deadline 6 15 (3561::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3561::reversedPrefix) [3970,4017,4071,4136,4193,4310,4633,4670,4676,4678,4699,4714,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3573 : FrontierSearch.empty block deadline 6 15 (3573::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3573::reversedPrefix) [3982,4029,4083,4205,4322,4437,4645,4682,4684,4688,4711,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3582 : FrontierSearch.empty block deadline 6 15 (3582::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3582::reversedPrefix) [3991,4038,4092,4157,4214,4331,4654,4691,4699,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3586 : FrontierSearch.empty block deadline 6 15 (3586::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3586::reversedPrefix) [3995,4042,4161,4218,4450,4658,4695,4701,4703,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3598 : FrontierSearch.empty block deadline 6 15 (3598::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3598::reversedPrefix) [4007,4054,4173,4230,4347,4462,4670,4707,4709,4713,4715]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3615 : FrontierSearch.empty block deadline 6 15 (3615::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3615::reversedPrefix) [4024,4071,4190,4247,4364,4479,4687,4724,4726,4730,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3617 : FrontierSearch.empty block deadline 6 15 (3617::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3617::reversedPrefix) [4127,4192,4249,4366,4481,4689,4726,4728,4732,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3655 : FrontierSearch.empty block deadline 6 15 (3655::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3655::reversedPrefix) [4064,4111,4165,4230,4287,4404,4519,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3655
