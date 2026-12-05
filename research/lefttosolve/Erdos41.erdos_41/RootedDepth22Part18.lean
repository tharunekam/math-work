module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3564 : FrontierCandidates.empty deadline 7 15 (3564::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3564::reversedPrefix) [4020,4196,4313,4636,4673,4675,4679,4702,4717,4729,4743,4746,4806,4896,4901,4910,4915,4924,4932,4933,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3573_3982 : FrontierCandidates.empty deadline 6 16 (3982::3573::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3982::3573::reversedPrefix) [5314,5328,5337,5350,5441,5652,5653,5707,5708,5726,5729,5735,5737,5759,5762,5788,5802,5819,5828,5833,5868,5888,5895,5897,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3573 : FrontierCandidates.empty deadline 7 15 (3573::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3573::reversedPrefix) [3982,4029,4205,4322,4437,4645,4682,4684,4688,4726,4738,4752,4755,4774,4885,4905,4910,4919,4924,4928,4933,4936,4941,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3573_3982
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3581 : FrontierCandidates.empty deadline 7 15 (3581::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3581::reversedPrefix) [3990,4037,4213,4445,4653,4719,4734,4746,4760,4763,4782,4823,4893,4913,4918,4927,4932,4936,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3582_3991 : FrontierCandidates.empty deadline 6 16 (3991::3582::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3991::3582::reversedPrefix) [5323,5337,5346,5351,5401,5589,5628,5661,5687,5699,5702,5732,5735,5744,5746,5755,5771,5789,5806,5811,5814,5828,5837,5877,5906]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3582 : FrontierCandidates.empty deadline 7 15 (3582::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3582::reversedPrefix) [3991,4038,4157,4214,4331,4654,4691,4699,4720,4735,4747,4761,4764,4783,4824,4894,4914,4919,4928,4933,4937,4942,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3582_3991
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3584_3993 : FrontierCandidates.empty deadline 6 16 (3993::3584::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3993::3584::reversedPrefix) [5339,5348,5353,5361,5403,5663,5664,5687,5704,5716,5719,5740,5748,5757,5770,5791,5799,5803,5813,5815,5816,5830,5838,5844,5882,5890,5906]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3584 : FrontierCandidates.empty deadline 7 15 (3584::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3584::reversedPrefix) [3993,4216,4333,4448,4695,4699,4701,4722,4737,4749,4763,4766,4785,4826,4896,4921,4930,4935,4939,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3584_3993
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3585 : FrontierCandidates.empty deadline 7 15 (3585::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3585::reversedPrefix) [4041,4217,4334,4449,4657,4738,4750,4764,4767,4786,4827,4917,4922,4931,4936,4940,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3586_3995 : FrontierCandidates.empty deadline 6 16 (3995::3586::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3995::3586::reversedPrefix) [5327,5341,5350,5363,5405,5454,5624,5665,5666,5691,5692,5703,5718,5720,5721,5736,5801,5817,5839,5840,5846,5881,5884,5910,5914]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3586 : FrontierCandidates.empty deadline 7 15 (3586::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3586::reversedPrefix) [3995,4042,4161,4218,4450,4658,4695,4701,4703,4724,4739,4751,4765,4768,4787,4828,4898,4918,4923,4932,4937,4941,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3586_3995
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3598 : FrontierCandidates.empty deadline 7 15 (3598::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3598::reversedPrefix) [4007,4054,4173,4230,4347,4462,4670,4707,4709,4713,4715,4736,4751,4763,4777,4780,4799,4840,4910,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3603 : FrontierCandidates.empty deadline 7 15 (3603::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3603::reversedPrefix) [4059,4178,4235,4352,4675,4712,4714,4718,4720,4741,4768,4782,4785,4804,4845,4915,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3604 : FrontierCandidates.empty deadline 7 15 (3604::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3604::reversedPrefix) [4060,4236,4468,4676,4713,4715,4719,4721,4742,4757,4769,4783,4786,4805,4846,4916,4936,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3607 : FrontierCandidates.empty deadline 7 15 (3607::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3607::reversedPrefix) [4016,4182,4239,4356,4471,4716,4718,4722,4745,4760,4772,4786,4789,4808,4849,4919,4939,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3609 : FrontierCandidates.empty deadline 7 15 (3609::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3609::reversedPrefix) [4065,4184,4241,4358,4473,4681,4718,4720,4724,4726,4747,4762,4774,4788,4791,4810,4851,4941,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3611 : FrontierCandidates.empty deadline 7 15 (3611::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3611::reversedPrefix) [4020,4067,4186,4243,4475,4683,4720,4722,4726,4728,4749,4764,4776,4790,4793,4812,4853,4923,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3612_4068 : FrontierCandidates.empty deadline 6 16 (4068::3612::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4068::3612::reversedPrefix) [5310,5431,5475,5524,5561,5650,5669,5693,5729,5739,5742,5762,5763,5765,5771,5776,5779,5793,5794,5799,5866,5887,5888,5894,5919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3612 : FrontierCandidates.empty deadline 7 15 (3612::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3612::reversedPrefix) [4021,4068,4187,4244,4476,4684,4721,4723,4727,4729,4750,4765,4791,4794,4813,4854,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3612_4068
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

private theorem part_3615 : FrontierCandidates.empty deadline 7 15 (3615::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3615::reversedPrefix) [4024,4071,4190,4247,4364,4479,4687,4724,4726,4730,4732,4753,4768,4780,4794,4797,4816,4857,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys18 : List Nat := [3564,3573,3581,3582,3584,3585,3586,3598,3603,3604,3607,3609,3611,3612,3615]

theorem holds18 : keys18.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys18,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3564
  next => exact part_3573
  next => exact part_3581
  next => exact part_3582
  next => exact part_3584
  next => exact part_3585
  next => exact part_3586
  next => exact part_3598
  next => exact part_3603
  next => exact part_3604
  next => exact part_3607
  next => exact part_3609
  next => exact part_3611
  next => exact part_3612
  next => exact part_3615

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds18
