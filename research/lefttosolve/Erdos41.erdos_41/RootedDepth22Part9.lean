module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3260_3669 : FrontierCandidates.empty deadline 6 16 (3669::3260::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3669::3260::reversedPrefix) [5001,5015,5024,5340,5410,5416,5422,5424,5433,5449,5467,5515,5520,5536,5548,5584,5603,5701,5710,5753,5761,5799,5814,5836,5856,5857,5882,5887,5907,5912,5913,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3260_3716 : FrontierCandidates.empty deadline 6 16 (3716::3260::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3716::3260::reversedPrefix) [5150,5298,5329,5341,5377,5390,5421,5459,5463,5542,5583,5605,5608,5610,5631,5644,5650,5693,5696,5711,5721,5732,5753,5838,5855,5857,5859,5864,5872,5875,5882,5901,5915,5919,5928,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3260_3892 : FrontierCandidates.empty deadline 6 16 (3892::3260::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3892::3260::reversedPrefix) [5001,5003,5007,5030,5134,5229,5252,5297,5351,5390,5399,5472,5566,5572,5633,5636,5653,5656,5662,5715,5737,5741,5761,5766,5784,5786,5804,5811,5861,5869,5872,5890,5897,5911,5913]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3260_4371 : FrontierCandidates.empty deadline 6 16 (4371::3260::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4371::3260::reversedPrefix) [5003,5524,5536,5572,5683,5805,5863,5864,5869,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3260 : FrontierCandidates.empty deadline 7 15 (3260::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3260::reversedPrefix) [3669,3716,3892,4124,4332,4369,4371,4375,4413,4439,4442,4461,4502,4592,4597,4606,4620,4623,4628,4629,4637,4665,4667,4670,4676,4713,4719,4752,4753,4758,4767,4817,4835,4840,4842,4858,4873,4878,4885,4887,4889,4903,4921,4930,4931,4934,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3260_3669
    next => exact part_3260_3716
    next => exact part_3260_3892
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => exact part_3260_4371
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3261_3717 : FrontierCandidates.empty deadline 6 16 (3717::3261::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3717::3261::reversedPrefix) [5080,5124,5210,5299,5342,5388,5397,5428,5460,5497,5543,5562,5571,5585,5611,5632,5652,5654,5755,5776,5822,5840,5844,5848,5852,5858,5861,5866,5877,5884,5901,5903,5916,5921,5929,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3261_3836 : FrontierCandidates.empty deadline 6 16 (3836::3261::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3836::3261::reversedPrefix) [5196,5328,5416,5465,5473,5567,5589,5616,5634,5651,5655,5673,5681,5683,5690,5706,5722,5726,5742,5744,5773,5785,5856,5866,5869,5877,5881,5885,5887,5895,5903,5905,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3261 : FrontierCandidates.empty deadline 7 15 (3261::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3261::reversedPrefix) [3717,3836,4333,4370,4376,4378,4426,4440,4443,4462,4503,4573,4593,4598,4607,4612,4616,4621,4624,4629,4630,4638,4677,4681,4686,4709,4714,4720,4753,4754,4759,4768,4807,4818,4841,4843,4859,4862,4876,4879,4886,4888,4890,4898,4900,4904,4917,4932,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3261_3717
    next => exact part_3261_3836
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3264 : FrontierCandidates.empty deadline 7 15 (3264::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3264::reversedPrefix) [4336,4373,4375,4379,4381,4443,4465,4506,4576,4596,4601,4610,4619,4624,4627,4632,4633,4641,4669,4674,4680,4684,4712,4717,4720,4757,4771,4810,4821,4844,4846,4865,4882,4889,4891,4893,4901,4903,4920,4934,4938,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3271 : FrontierCandidates.empty deadline 7 15 (3271::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3271::reversedPrefix) [4020,4343,4380,4382,4386,4388,4409,4436,4450,4453,4472,4603,4608,4617,4626,4639,4640,4648,4678,4681,4687,4691,4705,4719,4724,4727,4763,4764,4769,4778,4817,4843,4846,4872,4884,4886,4889,4896,4898,4900,4901,4908,4910,4914,4927,4932,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3274_3683 : FrontierCandidates.empty deadline 6 16 (3683::3274::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3683::3274::reversedPrefix) [5029,5038,5043,5051,5142,5406,5409,5427,5438,5447,5463,5493,5506,5569,5580,5589,5602,5630,5639,5699,5724,5729,5732,5752,5761,5772,5789,5798,5818,5819,5827,5844,5848,5870,5875,5910,5915]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3274_3730 : FrontierCandidates.empty deadline 6 16 (3730::3274::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3730::3274::reversedPrefix) [4972,5223,5343,5391,5410,5427,5473,5499,5597,5600,5622,5645,5649,5658,5665,5749,5773,5802,5818,5819,5835,5850,5852,5874,5878,5883,5892,5903,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3274_3906 : FrontierCandidates.empty deadline 6 16 (3906::3274::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3906::3274::reversedPrefix) [5015,5017,5044,5266,5311,5331,5354,5362,5413,5486,5549,5600,5649,5650,5670,5675,5676,5690,5698,5729,5732,5755,5769,5773,5774,5812,5814,5819,5825,5832,5875,5898,5922,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3274_4023 : FrontierCandidates.empty deadline 6 16 (4023::3274::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4023::3274::reversedPrefix) [4887,5202,5383,5391,5430,5433,5439,5476,5603,5621,5662,5684,5807,5869,5890,5891,5892,5913,5915,5922,5929,5931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3274 : FrontierCandidates.empty deadline 7 15 (3274::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3274::reversedPrefix) [3683,3730,3906,4023,4383,4385,4389,4412,4439,4453,4456,4475,4516,4586,4620,4625,4629,4642,4643,4651,4679,4681,4684,4699,4722,4727,4730,4733,4766,4767,4781,4820,4846,4849,4854,4872,4887,4901,4904,4913,4917,4930,4935,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3274_3683
    next => exact part_3274_3730
    next => exact part_3274_3906
    next => exact part_3274_4023
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys9 : List Nat := [3260,3261,3264,3271,3274]

theorem holds9 : keys9.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys9,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  next => exact part_3260
  next => exact part_3261
  next => exact part_3264
  next => exact part_3271
  next => exact part_3274

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds9
