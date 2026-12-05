module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3699 : FrontierCandidates.empty deadline 7 15 (3699::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3699::reversedPrefix) [4274,4331,4448,4563,4771,4810,4814,4816,4837,4852,4864,4878,4881,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3700 : FrontierCandidates.empty deadline 7 15 (3700::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3700::reversedPrefix) [4275,4332,4449,4564,4772,4809,4811,4815,4817,4838,4879,4882,4901,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3701 : FrontierCandidates.empty deadline 7 15 (3701::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3701::reversedPrefix) [4110,4157,4276,4333,4450,4773,4810,4818,4854,4866,4880,4883,4902,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3702 : FrontierCandidates.empty deadline 7 15 (3702::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3702::reversedPrefix) [4111,4334,4451,4566,4774,4813,4817,4819,4840,4855,4867,4881,4884,4903,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3703 : FrontierCandidates.empty deadline 7 15 (3703::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3703::reversedPrefix) [4335,4452,4567,4775,4814,4818,4841,4856,4868,4882,4885,4904,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3705 : FrontierCandidates.empty deadline 7 15 (3705::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3705::reversedPrefix) [4161,4280,4337,4454,4569,4777,4814,4822,4843,4858,4870,4884,4887,4906,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3707 : FrontierCandidates.empty deadline 7 15 (3707::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3707::reversedPrefix) [4116,4163,4339,4456,4779,4816,4818,4822,4860,4872,4886,4889,4908]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3709 : FrontierCandidates.empty deadline 7 15 (3709::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3709::reversedPrefix) [4165,4284,4341,4458,4573,4781,4818,4820,4826,4847,4874,4888,4891,4910]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3710 : FrontierCandidates.empty deadline 7 15 (3710::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3710::reversedPrefix) [4119,4166,4285,4459,4574,4819,4821,4825,4863,4875,4889,4892,4911]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3711 : FrontierCandidates.empty deadline 7 15 (3711::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3711::reversedPrefix) [4120,4167,4286,4343,4460,4575,4783,4820,4822,4826,4864,4876,4890,4893,4912]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3712 : FrontierCandidates.empty deadline 7 15 (3712::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3712::reversedPrefix) [4168,4287,4344,4461,4576,4784,4821,4823,4827,4829,4850,4865,4891,4894]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3714 : FrontierCandidates.empty deadline 7 15 (3714::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3714::reversedPrefix) [4123,4170,4289,4463,4578,4786,4823,4825,4829,4831,4852,4867,4879,4896,4915]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3715_4124 : FrontierCandidates.empty deadline 6 16 (4124::3715::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4124::3715::reversedPrefix) [5456,5470,5479,5484,5492,5534,5583,5696,5722,5761,5794,5795,5818,5820,5832,5847,5849,5850,5879,5888,5904,5922,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3715 : FrontierCandidates.empty deadline 7 15 (3715::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3715::reversedPrefix) [4124,4171,4290,4347,4464,4579,4787,4824,4826,4830,4832,4853,4868,4880,4894,4897,4916]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3715_4124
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

private theorem part_3716 : FrontierCandidates.empty deadline 7 15 (3716::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3716::reversedPrefix) [4172,4291,4348,4465,4580,4788,4825,4827,4831,4833,4854,4881,4895,4898,4917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3717 : FrontierCandidates.empty deadline 7 15 (3717::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3717::reversedPrefix) [4173,4292,4349,4466,4581,4789,4826,4828,4832,4834,4855,4870,4882,4896,4918]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3719 : FrontierCandidates.empty deadline 7 15 (3719::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3719::reversedPrefix) [4175,4294,4351,4468,4583,4791,4828,4830,4834,4836,4857,4872,4884,4898,4901,4920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3721 : FrontierCandidates.empty deadline 7 15 (3721::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3721::reversedPrefix) [4296,4470,4585,4793,4830,4832,4836,4838,4859,4900,4903,4922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3722 : FrontierCandidates.empty deadline 7 15 (3722::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3722::reversedPrefix) [4178,4297,4354,4471,4586,4794,4831,4833,4837,4839,4860,4887,4901,4904,4923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3723 : FrontierCandidates.empty deadline 7 15 (3723::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3723::reversedPrefix) [4132,4298,4355,4472,4795,4832,4834,4838,4840,4861,4876,4888,4902,4905,4924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3724 : FrontierCandidates.empty deadline 7 15 (3724::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3724::reversedPrefix) [4180,4356,4473,4588,4796,4833,4835,4839,4841,4877,4889,4903,4906,4925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3728 : FrontierCandidates.empty deadline 7 15 (3728::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3728::reversedPrefix) [4184,4477,4592,4800,4837,4839,4843,4845,4881,4907,4910,4929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3730 : FrontierCandidates.empty deadline 7 15 (3730::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3730::reversedPrefix) [4186,4362,4479,4594,4802,4839,4841,4845,4847,4868,4883,4895,4909,4912,4931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3731 : FrontierCandidates.empty deadline 7 15 (3731::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3731::reversedPrefix) [4140,4187,4306,4363,4480,4595,4803,4840,4842,4846,4848,4884,4896,4910,4913,4932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3732 : FrontierCandidates.empty deadline 7 15 (3732::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3732::reversedPrefix) [4141,4188,4307,4364,4481,4596,4804,4841,4843,4847,4849,4885,4897,4911,4914,4933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3733 : FrontierCandidates.empty deadline 7 15 (3733::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3733::reversedPrefix) [4142,4189,4482,4597,4805,4842,4844,4848,4850,4871,4886,4912,4915,4934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3738 : FrontierCandidates.empty deadline 7 15 (3738::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3738::reversedPrefix) [4147,4194,4313,4487,4602,4810,4847,4849,4853,4855,4876,4891,4917,4939]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3747 : FrontierCandidates.empty deadline 7 15 (3747::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3747::reversedPrefix) [4203,4322,4379,4496,4819,4856,4858,4862,4864,4885,4912,4929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3748 : FrontierCandidates.empty deadline 7 15 (3748::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3748::reversedPrefix) [4157,4204,4323,4380,4497,4612,4820,4857,4859,4863,4865,4886,4901,4913,4930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys21 : List Nat := [3699,3700,3701,3702,3703,3705,3707,3709,3710,3711,3712,3714,3715,3716,3717,3719,3721,3722,3723,3724,3726,3728,3730,3731,3732,3733,3738,3747,3748]

theorem holds21 : keys21.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys21,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3699
  next => exact part_3700
  next => exact part_3701
  next => exact part_3702
  next => exact part_3703
  next => exact part_3705
  next => exact part_3707
  next => exact part_3709
  next => exact part_3710
  next => exact part_3711
  next => exact part_3712
  next => exact part_3714
  next => exact part_3715
  next => exact part_3716
  next => exact part_3717
  next => exact part_3719
  next => exact part_3721
  next => exact part_3722
  next => exact part_3723
  next => exact part_3724
  next => decide +kernel
  next => exact part_3728
  next => exact part_3730
  next => exact part_3731
  next => exact part_3732
  next => exact part_3733
  next => exact part_3738
  next => exact part_3747
  next => exact part_3748

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds21
