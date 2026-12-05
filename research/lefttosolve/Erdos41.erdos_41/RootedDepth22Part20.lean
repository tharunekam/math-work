module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3662 : FrontierCandidates.empty deadline 7 15 (3662::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3662::reversedPrefix) [4071,4237,4294,4411,4526,4771,4773,4779,4800,4815,4827,4841,4844,4863,4904]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3664 : FrontierCandidates.empty deadline 7 15 (3664::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3664::reversedPrefix) [4120,4239,4296,4413,4528,4736,4773,4775,4779,4802,4829,4843,4846,4865,4906]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3666 : FrontierCandidates.empty deadline 7 15 (3666::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3666::reversedPrefix) [4241,4298,4415,4530,4775,4777,4781,4783,4804,4819,4831,4845,4848,4867,4908]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3667 : FrontierCandidates.empty deadline 7 15 (3667::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3667::reversedPrefix) [4123,4242,4416,4531,4739,4776,4782,4784,4805,4820,4832,4846,4849,4868,4909]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3668 : FrontierCandidates.empty deadline 7 15 (3668::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3668::reversedPrefix) [4124,4243,4300,4417,4740,4777,4779,4783,4785,4806,4821,4833,4847,4850,4869,4910]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3669 : FrontierCandidates.empty deadline 7 15 (3669::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3669::reversedPrefix) [4078,4418,4533,4741,4778,4780,4784,4786,4807,4822,4834,4851,4911]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3671 : FrontierCandidates.empty deadline 7 15 (3671::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3671::reversedPrefix) [4080,4127,4246,4420,4535,4743,4780,4782,4788,4809,4824,4836,4850,4853,4913]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3672 : FrontierCandidates.empty deadline 7 15 (3672::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3672::reversedPrefix) [4081,4247,4536,4744,4783,4787,4789,4810,4825,4837,4851,4873,4914]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3675 : FrontierCandidates.empty deadline 7 15 (3675::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3675::reversedPrefix) [4250,4307,4539,4747,4784,4786,4790,4792,4813,4828,4840,4854,4857,4876,4917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3679 : FrontierCandidates.empty deadline 7 15 (3679::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3679::reversedPrefix) [4088,4254,4311,4543,4751,4788,4794,4796,4817,4832,4844,4858,4861,4880,4921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3680 : FrontierCandidates.empty deadline 7 15 (3680::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3680::reversedPrefix) [4089,4136,4255,4312,4544,4752,4789,4795,4818,4833,4845,4859,4862,4881,4922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3681_4090 : FrontierCandidates.empty deadline 6 16 (4090::3681::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4090::3681::reversedPrefix) [5445,5450,5458,5549,5662,5688,5719,5727,5760,5786,5787,5801,5815,5837,5843,5854,5867,5870,5888,5900,5910,5913,5927,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3681 : FrontierCandidates.empty deadline 7 15 (3681::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3681::reversedPrefix) [4090,4430,4545,4753,4792,4796,4798,4819,4834,4846,4860,4863,4882,4923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3681_4090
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

private theorem part_3683 : FrontierCandidates.empty deadline 7 15 (3683::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3683::reversedPrefix) [4092,4258,4432,4547,4755,4792,4800,4821,4836,4848,4862,4865,4884,4925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3685 : FrontierCandidates.empty deadline 7 15 (3685::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3685::reversedPrefix) [4094,4141,4260,4317,4434,4549,4757,4794,4796,4800,4838,4850,4864,4867,4886,4927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3686 : FrontierCandidates.empty deadline 7 15 (3686::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3686::reversedPrefix) [4095,4142,4261,4318,4435,4550,4758,4795,4797,4801,4824,4839,4851,4865,4868,4887,4928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3688 : FrontierCandidates.empty deadline 7 15 (3688::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3688::reversedPrefix) [4144,4437,4552,4760,4797,4799,4805,4826,4853,4867,4870,4889,4930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3689 : FrontierCandidates.empty deadline 7 15 (3689::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3689::reversedPrefix) [4145,4264,4321,4438,4761,4798,4800,4804,4827,4842,4854,4868,4871,4890]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3693 : FrontierCandidates.empty deadline 7 15 (3693::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3693::reversedPrefix) [4102,4149,4268,4325,4442,4557,4765,4802,4804,4808,4810,4831,4846,4858,4872,4894,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3694 : FrontierCandidates.empty deadline 7 15 (3694::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3694::reversedPrefix) [4150,4269,4326,4443,4558,4766,4803,4805,4809,4811,4847,4859,4873,4876,4895,4936]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3695 : FrontierCandidates.empty deadline 7 15 (3695::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3695::reversedPrefix) [4104,4270,4327,4444,4559,4767,4806,4810,4812,4833,4848,4860,4874,4877,4896,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3696 : FrontierCandidates.empty deadline 7 15 (3696::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3696::reversedPrefix) [4105,4271,4328,4445,4768,4805,4807,4811,4813,4834,4849,4861,4875,4878,4897,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3697 : FrontierCandidates.empty deadline 7 15 (3697::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3697::reversedPrefix) [4106,4153,4329,4561,4769,4806,4812,4814,4835,4850,4862,4876,4879,4898,4939]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3698 : FrontierCandidates.empty deadline 7 15 (3698::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3698::reversedPrefix) [4107,4154,4273,4330,4447,4562,4770,4807,4809,4813,4815,4836,4851,4863,4877,4880,4899,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys20 : List Nat := [3662,3664,3666,3667,3668,3669,3671,3672,3675,3679,3680,3681,3683,3685,3686,3688,3689,3693,3694,3695,3696,3697,3698]

theorem holds20 : keys20.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys20,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3662
  next => exact part_3664
  next => exact part_3666
  next => exact part_3667
  next => exact part_3668
  next => exact part_3669
  next => exact part_3671
  next => exact part_3672
  next => exact part_3675
  next => exact part_3679
  next => exact part_3680
  next => exact part_3681
  next => exact part_3683
  next => exact part_3685
  next => exact part_3686
  next => exact part_3688
  next => exact part_3689
  next => exact part_3693
  next => exact part_3694
  next => exact part_3695
  next => exact part_3696
  next => exact part_3697
  next => exact part_3698

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds20
