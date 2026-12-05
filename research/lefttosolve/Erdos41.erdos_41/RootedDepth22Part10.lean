module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3277_3686 : FrontierCandidates.empty deadline 6 16 (3686::3277::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3686::3277::reversedPrefix) [5018,5046,5096,5145,5323,5412,5427,5433,5450,5501,5565,5575,5605,5642,5701,5732,5735,5736,5755,5758,5778,5800,5815,5853,5880,5893,5916,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3277_3733 : FrontierCandidates.empty deadline 6 16 (3733::3277::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3733::3277::reversedPrefix) [5140,5189,5315,5334,5348,5427,5428,5436,5596,5603,5622,5645,5651,5652,5658,5680,5689,5771,5779,5783,5790,5804,5805,5831,5853,5856,5860,5872,5876,5884,5889,5891,5893,5898,5906,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3277_3909 : FrontierCandidates.empty deadline 6 16 (3909::3277::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3909::3277::reversedPrefix) [5018,5024,5047,5241,5334,5368,5407,5416,5481,5507,5603,5605,5606,5656,5670,5678,5679,5689,5690,5701,5735,5754,5758,5776,5779,5815,5817,5827,5856,5904,5924,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3277 : FrontierCandidates.empty deadline 7 15 (3277::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3277::reversedPrefix) [3686,3733,3909,4141,4349,4386,4388,4392,4415,4430,4456,4459,4478,4609,4628,4632,4637,4640,4645,4654,4682,4684,4687,4702,4725,4730,4733,4736,4769,4770,4775,4784,4823,4834,4849,4852,4857,4859,4875,4878,4892,4907,4914,4916,4920,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3277_3686
    next => exact part_3277_3733
    next => exact part_3277_3909
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3289_3698 : FrontierCandidates.empty deadline 6 16 (3698::3289::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3698::3289::reversedPrefix) [5030,5053,5157,5327,5439,5451,5462,5496,5518,5544,5617,5632,5641,5661,5662,5675,5714,5739,5767,5782,5811,5828,5839,5865,5894,5904,5905,5914,5917,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3289_3921 : FrontierCandidates.empty deadline 6 16 (3921::3289::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3921::3289::reversedPrefix) [5036,5059,5163,5253,5380,5419,5428,5501,5595,5615,5629,5668,5691,5702,5705,5713,5747,5790,5795,5803,5839,5855,5864,5877,5898,5919,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3289 : FrontierCandidates.empty deadline 7 15 (3289::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3289::reversedPrefix) [3698,3921,4038,4153,4361,4404,4406,4442,4454,4468,4471,4490,4531,4601,4621,4626,4635,4640,4644,4649,4652,4658,4666,4699,4705,4709,4714,4723,4742,4748,4781,4782,4787,4796,4835,4846,4869,4871,4902,4904,4907,4916,4918,4932,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3289_3698
    next => exact part_3289_3921
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3292_3701 : FrontierCandidates.empty deadline 6 16 (3701::3292::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3701::3292::reversedPrefix) [5033,5338,5371,5442,5445,5454,5499,5507,5511,5521,5524,5545,5547,5568,5607,5616,5624,5635,5648,5657,5668,5681,5706,5746,5747,5768,5773,5780,5785,5797,5828,5830,5842,5845,5866,5883,5889,5900,5911,5920,5923,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3292_3748 : FrontierCandidates.empty deadline 6 16 (3748::3292::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3748::3292::reversedPrefix) [4990,5155,5182,5255,5361,5363,5428,5442,5445,5459,5568,5593,5616,5637,5639,5647,5667,5673,5674,5682,5685,5695,5711,5719,5753,5767,5785,5791,5797,5820,5862,5870,5871,5883,5906,5910,5914,5920,5921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3292_3867 : FrontierCandidates.empty deadline 6 16 (3867::3292::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3867::3292::reversedPrefix) [5218,5227,5272,5359,5447,5465,5480,5523,5528,5535,5537,5547,5628,5637,5673,5682,5687,5711,5712,5714,5716,5741,5753,5757,5766,5773,5804,5820,5830,5875,5904,5910,5918,5920,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3292_3924 : FrontierCandidates.empty deadline 6 16 (3924::3292::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3924::3292::reversedPrefix) [5033,5039,5062,5166,5329,5349,5372,5431,5522,5542,5604,5621,5635,5685,5694,5705,5708,5747,5768,5773,5791,5805,5806,5830,5843,5850,5871,5880,5904]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3292 : FrontierCandidates.empty deadline 7 15 (3292::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3292::reversedPrefix) [3701,3748,3867,3924,4041,4364,4401,4407,4409,4430,4445,4457,4471,4474,4493,4604,4624,4638,4643,4647,4652,4655,4661,4669,4699,4702,4712,4717,4726,4740,4748,4784,4785,4790,4799,4838,4849,4864,4872,4874,4890,4905,4907,4910,4917,4921,4922,4929,4931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3292_3701
    next => exact part_3292_3748
    next => exact part_3292_3867
    next => exact part_3292_3924
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3313_3722 : FrontierCandidates.empty deadline 6 16 (3722::3313::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3722::3313::reversedPrefix) [5054,5068,5090,5132,5181,5294,5392,5393,5418,5419,5463,5475,5477,5499,5528,5532,5542,5544,5545,5566,5573,5589,5637,5665,5685,5689,5699,5714,5717,5740,5789,5801,5827,5839,5867,5870,5887,5908,5920,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3313_3769 : FrontierCandidates.empty deadline 6 16 (3769::3313::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3769::3313::reversedPrefix) [5011,5132,5225,5262,5276,5382,5440,5443,5463,5474,5477,5500,5549,5589,5636,5637,5651,5658,5661,5666,5667,5668,5681,5694,5716,5730,5736,5738,5761,5896,5897,5904,5912,5913,5925,5928,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3313_3888 : FrontierCandidates.empty deadline 6 16 (3888::3313::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3888::3313::reversedPrefix) [5239,5248,5256,5293,5380,5486,5501,5517,5525,5694,5708,5737,5739,5742,5758,5785,5787,5794,5796,5807,5851,5862,5896,5921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3313_3945 : FrontierCandidates.empty deadline 6 16 (3945::3313::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3945::3313::reversedPrefix) [5054,5187,5305,5401,5404,5517,5525,5543,5563,5642,5668,5678,5686,5751,5768,5789,5794,5815,5826,5827,5851,5864,5892,5901,5908,5912,5922,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3313 : FrontierCandidates.empty deadline 7 15 (3313::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3313::reversedPrefix) [3722,3769,3888,3945,4062,4385,4422,4430,4451,4478,4492,4495,4555,4625,4645,4664,4673,4676,4681,4682,4718,4720,4723,4729,4733,4747,4766,4769,4772,4805,4806,4811,4820,4859,4870,4885,4893,4895,4911,4914,4926,4931,4942,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3313_3722
    next => exact part_3313_3769
    next => exact part_3313_3888
    next => exact part_3313_3945
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys10 : List Nat := [3277,3289,3292,3313]

theorem holds10 : keys10.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys10,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact part_3277
  next => exact part_3289
  next => exact part_3292
  next => exact part_3313

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds10
