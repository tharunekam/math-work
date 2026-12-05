module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3347 : FrontierCandidates.empty deadline 7 15 (3347::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3347::reversedPrefix) [3922,3979,4211,4419,4456,4458,4462,4464,4500,4512,4526,4529,4548,4679,4702,4707,4710,4715,4716,4724,4757,4767,4772,4781,4795,4800,4803,4839,4840,4845,4893,4904,4927,4929,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3350_3982 : FrontierCandidates.empty deadline 6 16 (3982::3350::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3982::3350::reversedPrefix) [5120,5314,5342,5387,5438,5480,5562,5580,5607,5625,5707,5726,5746,5751,5752,5774,5801,5808,5826,5827,5829,5833,5850,5851,5863,5876,5879,5895,5900,5901,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3350 : FrontierCandidates.empty deadline 7 15 (3350::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3350::reversedPrefix) [3982,4099,4214,4459,4461,4465,4467,4488,4503,4515,4529,4551,4662,4682,4701,4705,4710,4713,4718,4719,4727,4755,4757,4766,4770,4775,4784,4798,4803,4806,4809,4842,4843,4848,4907,4922,4930,4932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3350_3982
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3364_3773 : FrontierCandidates.empty deadline 6 16 (3773::3364::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3773::3364::reversedPrefix) [5232,5402,5410,5467,5470,5499,5520,5579,5619,5624,5652,5679,5686,5688,5716,5750,5753,5765,5768,5769,5781,5791,5819,5842,5864,5879,5888,5890,5903,5904,5909,5917,5918]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3364_3820 : FrontierCandidates.empty deadline 6 16 (3820::3364::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3820::3364::reversedPrefix) [5183,5227,5254,5276,5313,5327,5402,5433,5445,5481,5523,5545,5589,5665,5671,5688,5702,5712,5732,5735,5738,5739,5745,5748,5754,5763,5767,5769,5781,5783,5791,5813,5818,5825,5839,5840,5852,5858,5863,5904]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3364 : FrontierCandidates.empty deadline 7 15 (3364::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3364::reversedPrefix) [3773,3820,3939,4228,4436,4473,4475,4479,4481,4502,4517,4529,4543,4565,4606,4676,4710,4719,4727,4732,4733,4741,4771,4774,4780,4784,4789,4798,4812,4820,4823,4856,4857,4871,4910,4921,4936,4944,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3364_3773
    next => exact part_3364_3820
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3376_3785 : FrontierCandidates.empty deadline 6 16 (3785::3376::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3785::3376::reversedPrefix) [5117,5140,5153,5195,5244,5383,5414,5422,5479,5510,5526,5529,5532,5549,5600,5605,5622,5631,5671,5752,5777,5780,5792,5793,5801,5803,5805,5834,5835,5874,5888,5899,5912,5914,5915,5930,5933,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3376_4240 : FrontierCandidates.empty deadline 6 16 (4240::3376::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4240::3376::reversedPrefix) [4989,5357,5419,5422,5572,5586,5595,5600,5609,5665,5696,5699,5853,5877,5914,5920,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3376 : FrontierCandidates.empty deadline 7 15 (3376::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3376::reversedPrefix) [3785,4240,4485,4487,4491,4493,4514,4529,4541,4555,4558,4618,4688,4708,4713,4722,4727,4731,4736,4744,4745,4753,4781,4783,4786,4792,4796,4801,4824,4829,4832,4835,4868,4869,4874,4883,4922,4933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3376_3785
    next => exact part_3376_4240
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3381_3790 : FrontierCandidates.empty deadline 6 16 (3790::3381::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3790::3381::reversedPrefix) [5122,5145,5150,5460,5484,5501,5513,5516,5531,5534,5537,5543,5554,5596,5610,5613,5635,5641,5679,5709,5713,5746,5757,5782,5783,5785,5806,5835,5859,5869,5909,5922,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3381_3956 : FrontierCandidates.empty deadline 6 16 (3956::3381::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3956::3381::reversedPrefix) [5293,5316,5376,5513,5531,5536,5569,5583,5593,5624,5627,5636,5679,5699,5700,5709,5720,5736,5748,5762,5779,5782,5807,5830,5835,5842,5852,5862,5874,5875,5879,5909,5919,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3381 : FrontierCandidates.empty deadline 7 15 (3381::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3381::reversedPrefix) [3790,3956,4245,4490,4492,4498,4519,4560,4563,4623,4713,4718,4732,4736,4741,4744,4750,4788,4791,4797,4801,4806,4815,4834,4837,4840,4873,4879,4888,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3381_3790
    next => exact part_3381_3956
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3385_3841 : FrontierCandidates.empty deadline 6 16 (3841::3385::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3841::3385::reversedPrefix) [5083,5248,5275,5334,5423,5515,5521,5544,5549,5584,5618,5621,5695,5708,5709,5730,5733,5754,5790,5802,5805,5810,5812,5821,5833,5860,5861,5873,5887,5900]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3385_3960 : FrontierCandidates.empty deadline 6 16 (3960::3385::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3960::3385::reversedPrefix) [5311,5328,5535,5558,5621,5630,5640,5683,5703,5707,5713,5721,5730,5756,5814,5823,5839,5841,5850,5859,5868,5873,5878,5883,5886,5897,5909,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3385_4017 : FrontierCandidates.empty deadline 6 16 (4017::3385::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4017::3385::reversedPrefix) [5126,5128,5132,5155,5259,5349,5422,5515,5524,5615,5635,5660,5697,5728,5758,5786,5787,5823,5880,5884,5886,5891,5898,5899,5907,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3385 : FrontierCandidates.empty deadline 7 15 (3385::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3385::reversedPrefix) [3841,3960,4017,4249,4457,4494,4496,4500,4502,4523,4538,4550,4564,4567,4586,4627,4717,4731,4736,4740,4745,4748,4753,4754,4762,4790,4792,4795,4801,4805,4810,4819,4833,4838,4841,4844,4877,4878,4883,4892]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3385_3841
    next => exact part_3385_3960
    next => exact part_3385_4017
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3386 : FrontierCandidates.empty deadline 7 15 (3386::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3386::reversedPrefix) [3795,3842,3961,4250,4458,4495,4497,4501,4503,4524,4539,4565,4587,4628,4718,4723,4741,4746,4749,4754,4755,4763,4791,4793,4802,4811,4820,4834,4842,4845,4878,4879,4893,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys12 : List Nat := [3347,3350,3364,3376,3381,3385,3386]

theorem holds12 : keys12.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys12,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3347
  next => exact part_3350
  next => exact part_3364
  next => exact part_3376
  next => exact part_3381
  next => exact part_3385
  next => exact part_3386

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds12
