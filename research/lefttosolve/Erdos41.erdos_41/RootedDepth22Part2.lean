module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_2971_3546 : FrontierCandidates.empty deadline 6 16 (3546::2971::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3546::2971::reversedPrefix) [4966,5103,5126,5269,5289,5307,5310,5323,5338,5361,5365,5369,5391,5409,5416,5432,5436,5445,5454,5464,5541,5576,5591,5601,5615,5618,5644,5659,5662,5753,5801,5835,5844,5864,5869,5872,5887,5923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2971_3603 : FrontierCandidates.empty deadline 6 16 (3603::2971::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3603::2971::reversedPrefix) [4714,5110,5183,5201,5221,5228,5283,5372,5387,5409,5426,5452,5454,5493,5497,5499,5572,5580,5596,5598,5611,5623,5633,5656,5731,5744,5749,5752,5753,5769,5835,5846,5918,5923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2971_4082 : FrontierCandidates.empty deadline 6 16 (4082::2971::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4082::2971::reversedPrefix) [4714,5247,5283,5428,5445,5459,5498,5507,5589,5683,5697,5712,5743,5762,5805,5843,5846,5852,5874,5927,5931,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2971 : FrontierCandidates.empty deadline 7 15 (2971::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (2971::reversedPrefix) [3546,3603,4043,4082,4088,4124,4136,4150,4172,4213,4317,4322,4326,4334,4340,4348,4381,4396,4463,4478,4517,4528,4551,4553,4569,4584,4586,4596,4598,4601,4610,4632,4651,4669,4674,4714,4715,4726,4732,4735,4740,4741,4748,4751,4755,4763,4777,4786,4790,4791,4793,4794,4808,4815,4816,4817,4820,4822,4824,4825,4834,4838,4840,4841,4848,4857,4860,4861,4865,4867,4869,4870,4879,4886,4889,4894,4905,4908,4920,4924,4940,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_2971_3546
    next => exact part_2971_3603
    next => decide +kernel
    next => exact part_2971_4082
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3000_3456 : FrontierCandidates.empty deadline 6 16 (3456::3000::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3456::3000::reversedPrefix) [4963,5117,5127,5130,5161,5225,5233,5236,5254,5326,5355,5379,5381,5393,5399,5419,5463,5502,5523,5545,5557,5583,5588,5591,5668,5669,5681,5685,5702,5714,5717,5720,5778,5797,5803,5808,5839,5850,5851,5864,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3000_4111 : FrontierCandidates.empty deadline 6 16 (4111::3000::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4111::3000::reversedPrefix) [4743,5264,5312,5474,5516,5668,5740,5741,5772,5785,5816,5854,5864,5909,5926,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3000 : FrontierCandidates.empty deadline 7 15 (3000::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3000::reversedPrefix) [3456,4072,4111,4115,4117,4153,4182,4201,4332,4337,4363,4368,4369,4405,4410,4416,4420,4453,4492,4493,4507,4557,4575,4580,4582,4598,4613,4618,4625,4627,4629,4630,4637,4639,4643,4661,4670,4674,4695,4705,4743,4753,4761,4764,4769,4777,4780,4781,4784,4792,4798,4806,4815,4820,4822,4837,4844,4845,4846,4847,4849,4851,4853,4863,4869,4870,4874,4879,4881,4882,4886,4889,4890,4891,4892,4894,4896,4898,4899,4906,4913,4915,4918,4919,4923,4925,4928,4937,4943,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3000_3456
    next => decide +kernel
    next => exact part_3000_4111
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3022_3478 : FrontierCandidates.empty deadline 6 16 (3478::3022::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3478::3022::reversedPrefix) [4720,4885,5079,5093,5298,5346,5348,5370,5396,5406,5425,5439,5458,5528,5567,5597,5600,5601,5610,5627,5640,5670,5691,5717,5720,5763,5790,5800,5852,5862,5894,5895,5907]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3022_3654 : FrontierCandidates.empty deadline 6 16 (3654::3022::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3654::3022::reversedPrefix) [4896,5310,5328,5435,5517,5522,5528,5546,5560,5562,5566,5567,5601,5603,5621,5634,5674,5686,5700,5709,5713,5725,5784,5786,5790,5800,5810,5811,5812,5813,5815,5857,5860,5872,5876,5898,5900]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3022 : FrontierCandidates.empty deadline 7 15 (3022::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3022::reversedPrefix) [3478,3654,4094,4175,4187,4223,4264,4334,4359,4368,4373,4382,4432,4438,4442,4579,4597,4602,4620,4623,4635,4637,4640,4649,4651,4678,4683,4692,4717,4718,4719,4720,4753,4765,4766,4783,4786,4802,4803,4818,4828,4832,4837,4841,4842,4844,4848,4859,4866,4868,4875,4876,4885,4889,4890,4891,4892,4893,4896,4901,4903,4904,4913,4914,4916,4918,4919,4928,4930,4934,4935,4940,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3022_3478
    next => exact part_3022_3654
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys2 : List Nat := [2971,3000,3022]

theorem holds2 : keys2.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  next => exact part_2971
  next => exact part_3000
  next => exact part_3022

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds2
