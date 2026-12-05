module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3503 : FrontierSearch.empty block deadline 6 15 (3503::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3503::reversedPrefix) [3959,4078,4252,4367,4575,4612,4618,4620,4641,4682,4685,4704]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3509 : FrontierSearch.empty block deadline 6 15 (3509::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3509::reversedPrefix) [3918,3965,4019,4141,4258,4373,4581,4618,4620,4624,4626,4647,4662,4674,4688,4691,4710]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3513 : FrontierSearch.empty block deadline 6 15 (3513::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3513::reversedPrefix) [3922,3969,4023,4088,4145,4262,4585,4624,4628,4630,4651,4666,4678,4714]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3515 : FrontierSearch.empty block deadline 6 15 (3515::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3515::reversedPrefix) [3971,4025,4090,4147,4264,4379,4587,4624,4626,4630,4632,4653,4680,4716]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3522 : FrontierSearch.empty block deadline 6 15 (3522::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3522::reversedPrefix) [3931,3978,4154,4271,4386,4594,4631,4633,4637,4639,4675,4687,4701,4704,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3527 : FrontierSearch.empty block deadline 6 15 (3527::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3527::reversedPrefix) [3936,3983,4037,4102,4276,4599,4636,4638,4642,4644,4665,4680,4692,4706,4709,4728]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3529 : FrontierSearch.empty block deadline 6 15 (3529::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3529::reversedPrefix) [3938,3985,4104,4161,4393,4601,4638,4640,4644,4667,4682,4708,4711,4730]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3530 : FrontierSearch.empty block deadline 6 15 (3530::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3530::reversedPrefix) [3939,3986,4040,4105,4162,4602,4639,4641,4645,4647,4683,4695,4709,4712,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3533 : FrontierSearch.empty block deadline 6 15 (3533::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3533::reversedPrefix) [3942,3989,4043,4165,4282,4605,4642,4644,4648,4650,4686,4712,4715,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3535 : FrontierSearch.empty block deadline 6 15 (3535::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3535::reversedPrefix) [3944,3991,4045,4110,4167,4284,4607,4644,4650,4652,4673,4688,4700,4714,4717]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3540 : FrontierSearch.empty block deadline 6 15 (3540::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3540::reversedPrefix) [4050,4115,4172,4289,4404,4649,4651,4655,4657,4678,4705,4719,4722]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3543 : FrontierSearch.empty block deadline 6 15 (3543::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3543::reversedPrefix) [3952,3999,4053,4175,4292,4407,4652,4654,4658,4681,4708,4722,4725]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3546 : FrontierSearch.empty block deadline 6 15 (3546::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3546::reversedPrefix) [3955,4002,4178,4295,4410,4618,4655,4657,4661,4663,4684,4699,4711,4725,4728]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3547 : FrontierSearch.empty block deadline 6 15 (3547::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3547::reversedPrefix) [3956,4057,4296,4411,4619,4658,4662,4664,4685,4700,4712,4726,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3558 : FrontierSearch.empty block deadline 6 15 (3558::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3558::reversedPrefix) [3967,4014,4068,4190,4307,4422,4630,4667,4673,4675,4711,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3561 : FrontierSearch.empty block deadline 6 15 (3561::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3561::reversedPrefix) [3970,4017,4071,4136,4193,4310,4633,4670,4676,4678,4699,4714,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3573 : FrontierSearch.empty block deadline 6 15 (3573::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3573::reversedPrefix) [3982,4029,4083,4205,4322,4437,4645,4682,4684,4688,4711,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3582 : FrontierSearch.empty block deadline 6 15 (3582::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3582::reversedPrefix) [3991,4038,4092,4157,4214,4331,4654,4691,4699,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3586 : FrontierSearch.empty block deadline 6 15 (3586::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3586::reversedPrefix) [3995,4042,4161,4218,4450,4658,4695,4701,4703,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3598 : FrontierSearch.empty block deadline 6 15 (3598::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3598::reversedPrefix) [4007,4054,4173,4230,4347,4462,4670,4707,4709,4713,4715]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3615 : FrontierSearch.empty block deadline 6 15 (3615::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3615::reversedPrefix) [4024,4071,4190,4247,4364,4479,4687,4724,4726,4730,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3617 : FrontierSearch.empty block deadline 6 15 (3617::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3617::reversedPrefix) [4127,4192,4249,4366,4481,4689,4726,4728,4732,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3655 : FrontierSearch.empty block deadline 6 15 (3655::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3655::reversedPrefix) [4064,4111,4165,4230,4287,4404,4519,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3657 : FrontierSearch.empty block deadline 6 15 (3657::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3657::reversedPrefix) [4066,4167,4232,4289,4406,4521,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys4 : List Nat := [3501,3503,3509,3513,3515,3519,3522,3527,3529,3530,3533,3535,3540,3543,3546,3547,3558,3561,3564,3573,3581,3582,3584,3585,3586,3598,3603,3604,3607,3609,3611,3612,3615,3616,3617,3619,3621,3623,3625,3633,3635,3637,3638,3642,3644,3645,3646,3647,3650,3654,3655,3657,3658,3662,3664,3666,3667,3668,3669,3671]

theorem holds4 : keys4.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => decide +kernel
  next => exact part_3503
  next => exact part_3509
  next => exact part_3513
  next => exact part_3515
  next => decide +kernel
  next => exact part_3522
  next => exact part_3527
  next => exact part_3529
  next => exact part_3530
  next => exact part_3533
  next => exact part_3535
  next => exact part_3540
  next => exact part_3543
  next => exact part_3546
  next => exact part_3547
  next => exact part_3558
  next => exact part_3561
  next => decide +kernel
  next => exact part_3573
  next => decide +kernel
  next => exact part_3582
  next => decide +kernel
  next => decide +kernel
  next => exact part_3586
  next => exact part_3598
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => exact part_3615
  next => decide +kernel
  next => exact part_3617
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
  next => exact part_3655
  next => exact part_3657
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds4
