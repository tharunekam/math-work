module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3616 : FrontierCandidates.empty deadline 7 15 (3616::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3616::reversedPrefix) [4025,4072,4191,4248,4480,4688,4725,4727,4731,4733,4754,4769,4781,4795,4798,4817,4858]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3617 : FrontierCandidates.empty deadline 7 15 (3617::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3617::reversedPrefix) [4192,4249,4366,4481,4689,4726,4728,4732,4734,4755,4770,4782,4796,4799,4818,4859,4929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3619 : FrontierCandidates.empty deadline 7 15 (3619::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3619::reversedPrefix) [4028,4194,4251,4368,4483,4728,4730,4734,4736,4757,4772,4784,4798,4801,4820,4861,4931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3621 : FrontierCandidates.empty deadline 7 15 (3621::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3621::reversedPrefix) [4196,4253,4370,4485,4730,4732,4736,4738,4759,4786,4800,4803,4822,4863]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3623 : FrontierCandidates.empty deadline 7 15 (3623::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3623::reversedPrefix) [4079,4198,4255,4487,4695,4732,4734,4738,4740,4761,4788,4802,4805,4824,4865,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3625_4081 : FrontierCandidates.empty deadline 6 16 (4081::3625::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4081::3625::reversedPrefix) [5323,5444,5488,5515,5537,5574,5588,5682,5742,5752,5755,5761,5776,5778,5786,5789,5792,5807,5812,5814,5824,5861,5879,5900,5926,5932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3625 : FrontierCandidates.empty deadline 7 15 (3625::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3625::reversedPrefix) [4081,4200,4257,4374,4734,4736,4740,4742,4763,4778,4790,4804,4807,4826,4867,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3625_4081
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

private theorem part_3633 : FrontierCandidates.empty deadline 7 15 (3633::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3633::reversedPrefix) [4042,4089,4208,4382,4497,4705,4742,4744,4748,4750,4771,4786,4812,4815,4834,4875,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3635_4044 : FrontierCandidates.empty deadline 6 16 (4044::3635::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4044::3635::reversedPrefix) [5390,5399,5412,5454,5503,5642,5681,5714,5715,5740,5752,5767,5769,5808,5821,5824,5842,5850,5859,5864,5866,5881,5888,5889,5895,5911,5923,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3635 : FrontierCandidates.empty deadline 7 15 (3635::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3635::reversedPrefix) [4044,4210,4384,4499,4744,4746,4750,4752,4773,4788,4814,4817,4836,4877,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3635_4044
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

private theorem part_3637 : FrontierCandidates.empty deadline 7 15 (3637::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3637::reversedPrefix) [4093,4212,4269,4386,4501,4709,4746,4748,4752,4754,4775,4790,4802,4816,4819,4838,4879]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3638 : FrontierCandidates.empty deadline 7 15 (3638::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3638::reversedPrefix) [4047,4094,4213,4502,4710,4747,4749,4753,4755,4776,4791,4803,4817,4820,4839,4880]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3642_4274 : FrontierCandidates.empty deadline 6 16 (4274::3642::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4274::3642::reversedPrefix) [5383,5385,5389,5412,5516,5606,5679,5699,5733,5781,5831,5846,5849,5917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3642 : FrontierCandidates.empty deadline 7 15 (3642::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3642::reversedPrefix) [4217,4274,4506,4714,4751,4753,4757,4759,4780,4795,4807,4821,4824,4843,4884]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3642_4274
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

private theorem part_3644 : FrontierCandidates.empty deadline 7 15 (3644::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3644::reversedPrefix) [4053,4219,4276,4393,4755,4759,4761,4782,4797,4809,4823,4826,4845,4886]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3645 : FrontierCandidates.empty deadline 7 15 (3645::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3645::reversedPrefix) [4054,4509,4754,4756,4760,4762,4783,4798,4810,4824,4827,4846,4887]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3646 : FrontierCandidates.empty deadline 7 15 (3646::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3646::reversedPrefix) [4102,4221,4278,4395,4510,4718,4755,4761,4763,4784,4799,4811,4825,4828,4847,4888]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3647 : FrontierCandidates.empty deadline 7 15 (3647::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3647::reversedPrefix) [4396,4511,4719,4756,4758,4762,4764,4785,4800,4812,4829,4848,4889]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3650 : FrontierCandidates.empty deadline 7 15 (3650::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3650::reversedPrefix) [4059,4106,4225,4282,4514,4722,4759,4761,4767,4788,4803,4815,4829,4851,4892]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3654 : FrontierCandidates.empty deadline 7 15 (3654::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3654::reversedPrefix) [4110,4229,4286,4518,4726,4763,4765,4769,4771,4792,4807,4819,4833,4836,4855,4896]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3655 : FrontierCandidates.empty deadline 7 15 (3655::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3655::reversedPrefix) [4064,4111,4230,4287,4404,4519,4727,4764,4766,4770,4772,4793,4808,4837,4856,4897]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3657_4066 : FrontierCandidates.empty deadline 6 16 (4066::3657::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4066::3657::reversedPrefix) [5398,5412,5421,5434,5476,5638,5763,5789,5807,5810,5813,5819,5821,5872,5876,5886,5889,5903,5910,5912,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3657 : FrontierCandidates.empty deadline 7 15 (3657::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3657::reversedPrefix) [4066,4232,4289,4406,4521,4729,4766,4768,4772,4774,4795,4810,4822,4836,4839,4858,4899]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3657_4066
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

private theorem part_3658 : FrontierCandidates.empty deadline 7 15 (3658::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3658::reversedPrefix) [4067,4233,4290,4407,4522,4767,4773,4775,4796,4811,4823,4837,4840,4859,4900]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys19 : List Nat := [3616,3617,3619,3621,3623,3625,3633,3635,3637,3638,3642,3644,3645,3646,3647,3650,3654,3655,3657,3658]

theorem holds19 : keys19.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys19,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3616
  next => exact part_3617
  next => exact part_3619
  next => exact part_3621
  next => exact part_3623
  next => exact part_3625
  next => exact part_3633
  next => exact part_3635
  next => exact part_3637
  next => exact part_3638
  next => exact part_3642
  next => exact part_3644
  next => exact part_3645
  next => exact part_3646
  next => exact part_3647
  next => exact part_3650
  next => exact part_3654
  next => exact part_3655
  next => exact part_3657
  next => exact part_3658

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds19
