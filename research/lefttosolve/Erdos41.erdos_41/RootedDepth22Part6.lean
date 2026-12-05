module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3179_3635 : FrontierCandidates.empty deadline 6 16 (3635::3179::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3635::3179::reversedPrefix) [4877,4998,5142,5296,5309,5332,5340,5368,5378,5412,5455,5461,5526,5527,5534,5570,5591,5612,5628,5630,5680,5684,5694,5702,5737,5754,5757,5766,5780,5788,5801,5821,5823,5831,5842,5853,5854,5860,5866,5867,5868,5881,5911,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3179_3754 : FrontierCandidates.empty deadline 6 16 (3754::3179::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3754::3179::reversedPrefix) [5114,5122,5246,5311,5391,5425,5485,5497,5515,5518,5531,5580,5608,5617,5628,5653,5660,5707,5717,5723,5728,5749,5803,5805,5807,5821,5823,5825,5832,5852,5870,5873,5907,5919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3179 : FrontierCandidates.empty deadline 7 15 (3179::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3179::reversedPrefix) [3635,3754,4043,4251,4288,4290,4294,4317,4332,4358,4361,4380,4491,4511,4539,4542,4547,4548,4556,4584,4595,4599,4604,4613,4627,4632,4635,4638,4677,4686,4725,4736,4759,4777,4797,4808,4816,4822,4840,4847,4850,4853,4859,4873,4876,4877,4884,4902,4904,4905,4910,4912,4920,4922,4923,4926,4932,4934,4940,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3179_3635
    next => exact part_3179_3754
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3191_3647 : FrontierCandidates.empty deadline 6 16 (3647::3191::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3647::3191::reversedPrefix) [4889,5103,5140,5154,5248,5262,5321,5327,5342,5424,5427,5445,5467,5473,5492,5514,5517,5560,5565,5573,5594,5611,5618,5652,5654,5684,5704,5718,5719,5761,5775,5778,5790,5796,5812,5849,5860,5866,5877,5878,5885,5891,5905]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3191_3823 : FrontierCandidates.empty deadline 6 16 (3823::3191::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3823::3191::reversedPrefix) [4934,4961,5155,5160,5228,5271,5398,5441,5503,5517,5519,5566,5603,5604,5607,5645,5646,5668,5719,5731,5741,5794,5831,5855,5860,5866,5872,5876,5894,5899]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3191_4433 : FrontierCandidates.empty deadline 6 16 (4433::3191::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4433::3191::reversedPrefix) [4889,5297,5542,5544,5571,5586,5615,5745,5765,5770,5788,5843,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3191 : FrontierCandidates.empty deadline 7 15 (3191::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3191::reversedPrefix) [3647,3823,3940,4300,4306,4329,4344,4356,4370,4373,4392,4433,4503,4523,4528,4537,4551,4559,4560,4596,4598,4601,4625,4639,4647,4650,4683,4684,4748,4763,4766,4792,4806,4809,4821,4834,4852,4865,4871,4885,4886,4887,4888,4889,4894,4896,4902,4917,4922,4924,4934,4935,4944,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3191_3647
    next => exact part_3191_3823
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => exact part_3191_4433
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3193_4057 : FrontierCandidates.empty deadline 6 16 (4057::3193::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4057::3193::reversedPrefix) [4806,5174,5239,5299,5403,5412,5426,5477,5513,5516,5549,5670,5737,5754,5788,5798,5821,5872,5880,5903,5920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3193 : FrontierCandidates.empty deadline 7 15 (3193::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3193::reversedPrefix) [3768,3942,4057,4310,4331,4375,4435,4505,4525,4539,4548,4556,4562,4570,4598,4600,4609,4613,4618,4627,4641,4649,4652,4685,4686,4691,4739,4750,4768,4773,4791,4806,4811,4818,4830,4836,4861,4864,4867,4873,4887,4888,4889,4890,4891,4896,4898,4901,4904,4919,4924,4926,4934,4937,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => decide +kernel
    next => exact part_3193_4057
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3195_3604 : FrontierCandidates.empty deadline 6 16 (3604::3195::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3604::3195::reversedPrefix) [4936,4972,5063,5241,5274,5327,5330,5348,5351,5410,5427,5441,5449,5551,5565,5568,5571,5573,5619,5636,5695,5717,5739,5752,5820,5842,5850,5853,5879,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3195 : FrontierCandidates.empty deadline 7 15 (3195::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3195::reversedPrefix) [3604,3944,4306,4310,4312,4333,4348,4374,4396,4437,4507,4527,4541,4558,4563,4564,4600,4602,4605,4620,4629,4643,4648,4651,4654,4687,4688,4752,4770,4775,4777,4796,4808,4810,4813,4822,4832,4834,4851,4865,4866,4889,4891,4892,4893,4898,4900,4918,4921,4926,4928,4936,4938,4939,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3195_3604
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys6 : List Nat := [3179,3191,3193,3195]

theorem holds6 : keys6.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys6,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact part_3179
  next => exact part_3191
  next => exact part_3193
  next => exact part_3195

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds6
