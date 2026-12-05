module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3327_3902 : FrontierCandidates.empty deadline 6 16 (3902::3327::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3902::3327::reversedPrefix) [5239,5307,5322,5459,5529,5545,5558,5572,5573,5576,5582,5597,5628,5649,5655,5682,5683,5698,5721,5722,5725,5728,5765,5781,5783,5784,5799,5801,5814,5815,5825,5827,5866,5876]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3327_3959 : FrontierCandidates.empty deadline 6 16 (3959::3327::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3959::3327::reversedPrefix) [5068,5070,5074,5097,5201,5291,5296,5364,5415,5418,5466,5516,5534,5539,5577,5655,5670,5700,5703,5706,5728,5739,5778,5781,5782,5804,5822,5827,5829,5833,5849,5855,5871,5915,5926,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3327 : FrontierCandidates.empty deadline 7 15 (3327::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3327::reversedPrefix) [3902,3959,4191,4436,4438,4442,4444,4465,4480,4492,4506,4509,4528,4569,4639,4664,4673,4682,4687,4704,4732,4734,4737,4747,4752,4761,4775,4780,4783,4786,4820,4825,4834,4873,4884,4899,4902,4907,4909,4925,4928,4942,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3327_3902
    next => exact part_3327_3959
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3330_3905 : FrontierCandidates.empty deadline 6 16 (3905::3330::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3905::3330::reversedPrefix) [5256,5265,5273,5310,5462,5480,5503,5534,5548,5561,5566,5573,5575,5579,5600,5658,5711,5727,5728,5731,5742,5749,5750,5754,5768,5784,5786,5787,5802,5811,5817,5828,5830,5831,5842,5858,5910]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3330_3962 : FrontierCandidates.empty deadline 6 16 (3962::3330::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3962::3330::reversedPrefix) [5077,5100,5204,5294,5299,5322,5387,5410,5418,5421,5460,5469,5519,5587,5605,5618,5706,5709,5731,5742,5768,5781,5784,5785,5788,5807,5811,5829,5831,5836,5843,5844,5856,5881,5926,5931,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3330 : FrontierCandidates.empty deadline 7 15 (3330::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3330::reversedPrefix) [3905,3962,4079,4194,4441,4445,4447,4468,4483,4495,4509,4512,4531,4642,4662,4667,4676,4681,4685,4699,4707,4735,4737,4740,4746,4750,4755,4764,4778,4783,4786,4789,4822,4823,4828,4837,4876,4887,4905,4912,4928,4931,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3330_3905
    next => exact part_3330_3962
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3335_3791 : FrontierCandidates.empty deadline 6 16 (3791::3335::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3791::3335::reversedPrefix) [5033,5154,5198,5225,5392,5406,5465,5485,5486,5494,5502,5571,5610,5636,5654,5680,5690,5709,5710,5719,5725,5738,5755,5758,5760,5768,5771,5796,5840,5848,5871]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3335_3967 : FrontierCandidates.empty deadline 6 16 (3967::3335::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3967::3335::reversedPrefix) [5076,5209,5299,5304,5392,5415,5465,5539,5592,5623,5690,5692,5786,5812,5830,5841,5849,5859,5914,5916,5931,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3335 : FrontierCandidates.empty deadline 7 15 (3335::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3335::reversedPrefix) [3791,3967,4199,4407,4444,4450,4452,4473,4488,4500,4514,4517,4536,4647,4667,4681,4686,4695,4703,4704,4740,4742,4745,4751,4755,4760,4769,4783,4788,4791,4833,4892,4907,4915,4917,4933,4936]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3335_3791
    next => exact part_3335_3967
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3343_3799 : FrontierCandidates.empty deadline 6 16 (3799::3343::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3799::3343::reversedPrefix) [5162,5206,5233,5255,5292,5381,5400,5424,5460,5479,5507,5510,5530,5568,5625,5644,5681,5690,5693,5696,5697,5711,5712,5714,5718,5725,5727,5760,5776,5797,5818,5856,5887,5919,5922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3343_3918 : FrontierCandidates.empty deadline 6 16 (3918::3343::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3918::3343::reversedPrefix) [5255,5269,5323,5338,5493,5498,5516,5531,5545,5555,5561,5574,5592,5644,5649,5710,5714,5737,5755,5769,5797,5799,5800,5815,5831,5836,5837,5843,5855,5867]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3343 : FrontierCandidates.empty deadline 7 15 (3343::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3343::reversedPrefix) [3752,3799,3918,4207,4415,4452,4454,4458,4460,4481,4496,4522,4525,4544,4585,4655,4675,4680,4689,4706,4711,4712,4720,4748,4750,4759,4763,4768,4777,4791,4796,4799,4802,4835,4836,4841,4850,4889,4900,4915,4918,4923,4925,4941,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3343_3799
    next => exact part_3343_3918
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3346_3755 : FrontierCandidates.empty deadline 6 16 (3755::3346::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3755::3346::reversedPrefix) [5110,5327,5353,5463,5466,5499,5553,5565,5575,5652,5653,5724,5732,5736,5748,5751,5763,5775,5839,5868,5870,5874,5875,5882,5896,5916,5921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3346_3802 : FrontierCandidates.empty deadline 6 16 (3802::3346::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3802::3346::reversedPrefix) [5236,5258,5384,5427,5463,5476,5497,5505,5507,5513,5528,5533,5535,5549,5571,5622,5653,5696,5699,5714,5715,5717,5720,5727,5737,5745,5766,5782,5795,5809,5818,5822,5861,5904,5921,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3346_3921 : FrontierCandidates.empty deadline 6 16 (3921::3346::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3921::3346::reversedPrefix) [5258,5272,5289,5326,5341,5413,5496,5558,5582,5591,5616,5652,5665,5736,5741,5743,5765,5766,5772,5775,5795,5800,5803,5818,5820,5834,5839,5874,5890,5916]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3346_3978 : FrontierCandidates.empty deadline 6 16 (3978::3346::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3978::3346::reversedPrefix) [5087,5116,5220,5315,5434,5437,5476,5550,5553,5576,5596,5725,5739,5748,5800,5822,5825,5827,5829,5852,5860,5868,5875,5896]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3346 : FrontierCandidates.empty deadline 7 15 (3346::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3346::reversedPrefix) [3755,3802,3921,3978,4095,4210,4418,4455,4457,4461,4463,4484,4499,4511,4525,4528,4547,4588,4658,4683,4692,4701,4714,4715,4723,4751,4753,4756,4762,4766,4780,4794,4799,4802,4805,4838,4839,4844,4892,4918,4921,4928,4944,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3346_3755
    next => exact part_3346_3802
    next => exact part_3346_3921
    next => exact part_3346_3978
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys11 : List Nat := [3327,3330,3335,3343,3346]

theorem holds11 : keys11.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys11,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  next => exact part_3327
  next => exact part_3330
  next => exact part_3335
  next => exact part_3343
  next => exact part_3346

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds11
