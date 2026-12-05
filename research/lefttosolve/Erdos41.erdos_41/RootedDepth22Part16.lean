module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3484 : FrontierCandidates.empty deadline 7 15 (3484::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3484::reversedPrefix) [3940,4059,4116,4233,4348,4556,4593,4595,4599,4601,4649,4663,4666,4685,4726,4796,4816,4821,4830,4835,4839,4844,4847,4852,4853,4861,4889,4891,4900,4904,4909,4918,4932,4937,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3485_3894 : FrontierCandidates.empty deadline 6 16 (3894::3485::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3894::3485::reversedPrefix) [5226,5240,5249,5262,5353,5466,5531,5564,5565,5588,5602,5605,5617,5620,5638,5649,5658,5692,5709,5739,5745,5807,5861,5871,5874,5886,5887,5889,5899,5910,5914]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3485_3941 : FrontierCandidates.empty deadline 6 16 (3941::3485::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3941::3485::reversedPrefix) [5183,5348,5375,5434,5448,5523,5542,5554,5556,5566,5602,5612,5615,5638,5644,5646,5649,5652,5684,5721,5739,5786,5792,5804,5811,5832,5840,5866,5876,5908,5910,5921,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3485 : FrontierCandidates.empty deadline 7 15 (3485::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3485::reversedPrefix) [3894,3941,4060,4117,4234,4349,4557,4594,4596,4600,4602,4623,4638,4650,4664,4686,4727,4797,4817,4822,4831,4836,4840,4848,4853,4854,4890,4892,4895,4901,4910,4919,4933,4938,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3485_3894
    next => exact part_3485_3941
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3489_3898 : FrontierCandidates.empty deadline 6 16 (3898::3489::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3898::3489::reversedPrefix) [5230,5244,5253,5266,5308,5470,5527,5535,5568,5569,5592,5594,5606,5609,5623,5639,5645,5651,5653,5662,5713,5720,5743,5744,5749,5765,5777,5811,5861,5862,5879,5891,5893,5894,5905,5906,5918]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3489_3945 : FrontierCandidates.empty deadline 6 16 (3945::3489::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3945::3489::reversedPrefix) [5187,5308,5352,5401,5452,5560,5570,5619,5625,5639,5640,5642,5653,5670,5688,5692,5714,5771,5790,5799,5808,5812,5815,5836,5839,5844,5857,5858,5860,5879,5901,5908,5916]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3489 : FrontierCandidates.empty deadline 7 15 (3489::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3489::reversedPrefix) [3898,3945,4064,4238,4561,4598,4600,4604,4606,4627,4642,4654,4731,4801,4821,4826,4835,4840,4844,4852,4857,4858,4894,4896,4899,4905,4909,4914,4923,4937,4942,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3489_3898
    next => exact part_3489_3945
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
    next => decide +kernel
    next => decide +kernel

private theorem part_3491_3947 : FrontierCandidates.empty deadline 6 16 (3947::3491::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3947::3491::reversedPrefix) [5310,5354,5381,5440,5529,5548,5618,5627,5641,5644,5650,5652,5658,5694,5727,5766,5798,5814,5839,5844,5862,5870,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3491 : FrontierCandidates.empty deadline 7 15 (3491::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3491::reversedPrefix) [3947,4066,4240,4355,4563,4600,4602,4606,4608,4629,4644,4670,4692,4803,4823,4828,4837,4842,4846,4851,4854,4859,4860,4868,4898,4901,4907,4911,4925,4939,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3491_3947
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
    next => decide +kernel
    next => decide +kernel

private theorem part_3500_3909 : FrontierCandidates.empty deadline 6 16 (3909::3500::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3909::3500::reversedPrefix) [5241,5264,5269,5277,5319,5368,5481,5507,5538,5546,5579,5580,5606,5632,5635,5650,5653,5656,5662,5664,5673,5754,5795,5807,5815,5824,5852,5870,5873,5890,5901,5902,5904,5916,5917,5924,5927,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3500_3956 : FrontierCandidates.empty deadline 6 16 (3956::3500::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3956::3500::reversedPrefix) [5198,5363,5449,5538,5557,5569,5571,5627,5630,5636,5650,5653,5659,5664,5682,5736,5754,5824,5848,5874,5875,5879,5881,5882,5917,5923,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3500_4132 : FrontierCandidates.empty deadline 6 16 (4132::3500::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4132::3500::reversedPrefix) [5241,5243,5247,5270,5374,5464,5469,5492,5537,5557,5580,5591,5630,5639,5712,5750,5757,5775,5788,5806,5812,5858,5865,5873,5875,5879,5896,5902,5916,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3500 : FrontierCandidates.empty deadline 7 15 (3500::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3500::reversedPrefix) [3909,3956,4132,4249,4364,4609,4617,4638,4653,4679,4682,4701,4742,4812,4832,4837,4846,4851,4855,4860,4863,4868,4869,4877,4905,4907,4910,4916,4920,4925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3500_3909
    next => exact part_3500_3956
    next => exact part_3500_4132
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

private theorem part_3501 : FrontierCandidates.empty deadline 7 15 (3501::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3501::reversedPrefix) [3957,4250,4573,4610,4612,4616,4618,4654,4666,4680,4683,4743,4813,4833,4838,4847,4852,4856,4861,4864,4869,4870,4878,4906,4911,4917,4921,4926,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3503_3959 : FrontierCandidates.empty deadline 6 16 (3959::3503::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3959::3503::reversedPrefix) [5322,5366,5393,5560,5572,5633,5639,5653,5654,5656,5662,5667,5670,5685,5728,5757,5778,5779,5785,5804,5822,5826,5827,5850,5857,5872,5885,5887,5894,5902,5923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3503 : FrontierCandidates.empty deadline 7 15 (3503::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3503::reversedPrefix) [3959,4078,4252,4367,4575,4612,4618,4620,4641,4682,4685,4704,4745,4815,4835,4840,4849,4854,4858,4863,4866,4871,4872,4880,4908,4910,4913,4919,4923,4928,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3503_3959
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
    next => decide +kernel
    next => decide +kernel

private theorem part_3509_3965 : FrontierCandidates.empty deadline 6 16 (3965::3509::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3965::3509::reversedPrefix) [5207,5372,5399,5458,5472,5566,5580,5590,5645,5659,5660,5668,5673,5745,5763,5791,5816,5832,5833,5835,5854,5859,5862,5880,5884,5888,5891,5893,5899,5900,5914]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3509 : FrontierCandidates.empty deadline 7 15 (3509::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3509::reversedPrefix) [3918,3965,4141,4258,4373,4581,4618,4620,4624,4626,4647,4662,4674,4688,4691,4710,4751,4821,4841,4846,4855,4860,4864,4869,4872,4877,4878,4886,4914,4916,4919,4925,4929,4934,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3509_3965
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
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3513_3969 : FrontierCandidates.empty deadline 6 16 (3969::3513::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3969::3513::reversedPrefix) [5211,5332,5425,5476,5570,5584,5663,5666,5674,5680,5694,5700,5702,5738,5746,5795,5814,5820,5839,5858,5860,5863,5867,5884,5887,5888,5892,5906,5932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3513 : FrontierCandidates.empty deadline 7 15 (3513::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3513::reversedPrefix) [3922,3969,4088,4145,4262,4585,4624,4628,4630,4651,4666,4678,4714,4755,4845,4850,4859,4864,4868,4873,4876,4881,4882,4890,4920,4923,4929,4933,4938,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3513_3969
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

private theorem part_3515 : FrontierCandidates.empty deadline 7 15 (3515::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3515::reversedPrefix) [3971,4090,4147,4264,4379,4587,4626,4630,4632,4653,4680,4716,4827,4847,4861,4866,4870,4875,4878,4883,4884,4892,4920,4925,4931,4935,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3519 : FrontierCandidates.empty deadline 7 15 (3519::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3519::reversedPrefix) [4094,4268,4383,4628,4636,4657,4684,4701,4720,4761,4831,4851,4856,4865,4870,4874,4879,4882,4887,4888,4896,4924,4929,4935,4939]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys16 : List Nat := [3484,3485,3489,3491,3500,3501,3503,3509,3513,3515,3519]

theorem holds16 : keys16.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys16,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3484
  next => exact part_3485
  next => exact part_3489
  next => exact part_3491
  next => exact part_3500
  next => exact part_3501
  next => exact part_3503
  next => exact part_3509
  next => exact part_3513
  next => exact part_3515
  next => exact part_3519

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds16
