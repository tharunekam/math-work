module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3522 : FrontierCandidates.empty deadline 7 15 (3522::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3522::reversedPrefix) [3931,3978,4154,4271,4386,4594,4631,4633,4637,4639,4675,4687,4701,4704,4723,4764,4834,4854,4859,4868,4873,4877,4882,4885,4890,4891,4899,4927,4929,4938,4942,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3527_3983 : FrontierCandidates.empty deadline 6 16 (3983::3527::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3983::3527::reversedPrefix) [5225,5346,5417,5439,5565,5596,5598,5608,5686,5691,5694,5708,5709,5716,5730,5763,5781,5803,5828,5834,5853,5874,5875,5895,5898,5902,5911,5920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3527 : FrontierCandidates.empty deadline 7 15 (3527::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3527::reversedPrefix) [3936,3983,4102,4276,4599,4636,4638,4644,4665,4680,4692,4706,4709,4728,4769,4839,4859,4864,4873,4878,4882,4887,4890,4895,4896,4904,4932,4934,4937,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3527_3983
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3529_3985 : FrontierCandidates.empty deadline 6 16 (3985::3529::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3985::3529::reversedPrefix) [5227,5348,5419,5441,5478,5567,5586,5598,5600,5610,5656,5665,5680,5688,5690,5693,5711,5728,5732,5811,5830,5836,5839,5852,5853,5867,5874,5879,5882,5919,5920,5928,5932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3529 : FrontierCandidates.empty deadline 7 15 (3529::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3529::reversedPrefix) [3938,3985,4104,4161,4393,4601,4638,4640,4644,4667,4682,4708,4711,4730,4771,4841,4861,4866,4875,4884,4889,4892,4897,4898,4906,4934,4936,4939,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3529_3985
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3530_3986 : FrontierCandidates.empty deadline 6 16 (3986::3530::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3986::3530::reversedPrefix) [5228,5349,5393,5420,5479,5568,5599,5611,5657,5666,5689,5697,5719,5755,5805,5812,5831,5837,5840,5853,5854,5875,5877,5880,5884,5901,5904,5911,5921,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3530 : FrontierCandidates.empty deadline 7 15 (3530::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3530::reversedPrefix) [3939,3986,4105,4162,4602,4639,4641,4645,4647,4683,4695,4709,4712,4731,4772,4842,4862,4867,4876,4881,4885,4890,4893,4898,4899,4907,4937,4940,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3530_3986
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3533_3989 : FrontierCandidates.empty deadline 6 16 (3989::3533::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3989::3533::reversedPrefix) [5396,5423,5571,5602,5604,5614,5650,5663,5715,5720,5722,5736,5758,5809,5815,5840,5843,5859,5871,5878,5880,5881,5883,5886,5887,5888,5902,5907,5914,5917,5923,5924,5932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3533 : FrontierCandidates.empty deadline 7 15 (3533::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3533::reversedPrefix) [3942,3989,4165,4282,4605,4642,4644,4648,4650,4686,4712,4715,4734,4775,4870,4879,4884,4893,4896,4901,4902,4910,4938,4940,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3533_3989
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

private theorem part_3535_3991 : FrontierCandidates.empty deadline 6 16 (3991::3535::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3991::3535::reversedPrefix) [5233,5354,5398,5484,5573,5606,5616,5652,5662,5699,5702,5724,5734,5738,5842,5854,5858,5882,5883,5885,5890,5904,5906,5914,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3535 : FrontierCandidates.empty deadline 7 15 (3535::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3535::reversedPrefix) [3944,3991,4110,4167,4284,4607,4644,4650,4652,4673,4688,4700,4714,4717,4777,4847,4867,4872,4881,4886,4895,4898,4903,4904,4912,4940,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3535_3991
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
    next => decide +kernel
    next => decide +kernel

private theorem part_3540 : FrontierCandidates.empty deadline 7 15 (3540::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3540::reversedPrefix) [4115,4172,4289,4404,4649,4651,4655,4657,4678,4705,4719,4722,4741,4782,4852,4872,4877,4886,4891,4895,4903,4908,4909,4917,4945,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3543_3952 : FrontierCandidates.empty deadline 6 16 (3952::3543::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3952::3543::reversedPrefix) [5284,5298,5307,5312,5362,5411,5550,5581,5589,5622,5623,5648,5649,5675,5677,5693,5699,5705,5716,5750,5762,5774,5798,5849,5858,5867,5919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3543_4175 : FrontierCandidates.empty deadline 6 16 (4175::3543::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4175::3543::reversedPrefix) [5284,5286,5290,5313,5417,5507,5512,5535,5580,5600,5623,5634,5682,5747,5773,5800,5818,5831,5849,5855,5869,5886,5898,5900,5916,5918,5919,5922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3543 : FrontierCandidates.empty deadline 7 15 (3543::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3543::reversedPrefix) [3952,3999,4175,4292,4407,4652,4654,4658,4681,4708,4722,4725,4744,4785,4855,4875,4880,4889,4894,4898,4903,4911,4912,4920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3543_3952
    next => decide +kernel
    next => exact part_3543_4175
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

private theorem part_3546_3955 : FrontierCandidates.empty deadline 6 16 (3955::3546::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3955::3546::reversedPrefix) [5301,5310,5315,5365,5414,5553,5584,5649,5663,5678,5681,5699,5708,5710,5719,5753,5765,5801,5806,5834,5841,5861,5889,5916]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3546 : FrontierCandidates.empty deadline 7 15 (3546::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3546::reversedPrefix) [3955,4002,4178,4295,4410,4618,4655,4657,4661,4663,4684,4699,4711,4725,4728,4747,4858,4878,4892,4897,4901,4906,4909,4915,4923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3546_3955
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
    next => decide +kernel

private theorem part_3547 : FrontierCandidates.empty deadline 7 15 (3547::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3547::reversedPrefix) [3956,4296,4411,4619,4658,4662,4664,4685,4700,4712,4726,4729,4748,4789,4859,4879,4884,4898,4902,4907,4910,4915,4924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3558_4014 : FrontierCandidates.empty deadline 6 16 (4014::3558::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4014::3558::reversedPrefix) [5256,5377,5421,5448,5470,5521,5615,5627,5685,5688,5708,5709,5722,5745,5757,5761,5833,5859,5865,5868,5877,5896,5911,5929,5932,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3558 : FrontierCandidates.empty deadline 7 15 (3558::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3558::reversedPrefix) [3967,4014,4190,4307,4422,4630,4667,4673,4675,4711,4723,4737,4740,4759,4800,4870,4890,4904,4909,4913,4918,4921,4926,4927,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3558_4014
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

private theorem part_3561_4017 : FrontierCandidates.empty deadline 6 16 (4017::3561::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4017::3561::reversedPrefix) [5259,5380,5424,5451,5510,5524,5618,5630,5632,5642,5688,5691,5697,5711,5714,5720,5728,5764,5786,5836,5843,5871,5880,5899,5906,5915,5916]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3561 : FrontierCandidates.empty deadline 7 15 (3561::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3561::reversedPrefix) [3970,4017,4136,4193,4310,4633,4670,4676,4678,4699,4714,4726,4740,4743,4762,4803,4873,4893,4898,4907,4912,4916,4924,4929,4930,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3561_4017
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
    next => decide +kernel

def keys17 : List Nat := [3522,3527,3529,3530,3533,3535,3540,3543,3546,3547,3558,3561]

theorem holds17 : keys17.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys17,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds17
