module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3196 : FrontierCandidates.empty deadline 7 15 (3196::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3196::reversedPrefix) [4060,4268,4307,4311,4313,4334,4349,4361,4375,4438,4508,4528,4533,4542,4547,4551,4556,4565,4573,4601,4606,4612,4621,4630,4649,4655,4688,4689,4753,4768,4776,4778,4797,4809,4811,4835,4866,4867,4870,4876,4890,4891,4893,4894,4899,4901,4904,4907,4927,4929,4939,4940,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3203_3612 : FrontierCandidates.empty deadline 6 16 (3612::3203::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3612::3203::reversedPrefix) [4944,4967,5022,5308,5323,5335,5353,5367,5410,5422,5427,5434,5457,5479,5491,5527,5568,5581,5589,5607,5619,5630,5731,5732,5742,5743,5773,5798,5799,5831,5836,5855,5858,5866,5867,5869,5879,5922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3203_3778 : FrontierCandidates.empty deadline 6 16 (3778::3203::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3778::3203::reversedPrefix) [5353,5407,5434,5439,5473,5504,5509,5522,5539,5548,5574,5576,5652,5657,5660,5697,5701,5742,5747,5783,5786,5794,5799,5824,5828,5829,5833,5850,5869,5879,5880,5910,5921,5924,5926,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3203_3952 : FrontierCandidates.empty deadline 6 16 (3952::3203::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3952::3203::reversedPrefix) [4816,5284,5359,5445,5509,5527,5579,5581,5613,5648,5660,5678,5696,5722,5729,5748,5798,5799,5805,5829,5831,5850,5867,5871,5908,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3203 : FrontierCandidates.empty deadline 7 15 (3203::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3203::reversedPrefix) [3612,3778,3952,4067,4275,4314,4318,4356,4368,4382,4385,4404,4445,4515,4535,4549,4554,4558,4580,4610,4613,4619,4628,4637,4651,4662,4695,4701,4710,4749,4760,4775,4778,4801,4816,4821,4830,4832,4833,4846,4859,4864,4873,4898,4899,4900,4901,4908,4911,4914,4926,4929,4934,4944,4946,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3203_3612
    next => exact part_3203_3778
    next => exact part_3203_3952
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3205 : FrontierCandidates.empty deadline 7 15 (3205::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3205::reversedPrefix) [3954,4314,4322,4343,4358,4384,4447,4517,4537,4542,4551,4556,4560,4565,4573,4574,4610,4612,4625,4630,4639,4653,4658,4661,4664,4703,4712,4777,4780,4785,4820,4830,4834,4835,4842,4879,4885,4899,4900,4902,4903,4908,4913,4916,4928,4930,4931,4936,4938,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3209_3784 : FrontierCandidates.empty deadline 6 16 (3784::3209::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3784::3209::reversedPrefix) [5135,5413,5507,5531,5545,5548,5565,5599,5607,5638,5654,5681,5709,5745,5814,5825,5837,5841,5853,5862,5885,5912,5930,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3209_3841 : FrontierCandidates.empty deadline 6 16 (3841::3209::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3841::3209::reversedPrefix) [4979,5201,5266,5297,5413,5552,5602,5622,5625,5664,5690,5704,5709,5738,5759,5767,5788,5837,5848,5862,5882,5891,5896,5912,5930,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3209 : FrontierCandidates.empty deadline 7 15 (3209::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3209::reversedPrefix) [3784,3841,3958,4281,4318,4326,4347,4362,4374,4388,4410,4451,4521,4541,4555,4560,4564,4569,4586,4616,4619,4625,4657,4662,4665,4702,4707,4716,4755,4781,4784,4789,4791,4810,4824,4834,4836,4838,4839,4846,4870,4879,4905,4907,4912,4914,4917,4920,4932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3209_3784
    next => exact part_3209_3841
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys7 : List Nat := [3196,3203,3205,3209]

theorem holds7 : keys7.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys7,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact part_3196
  next => exact part_3203
  next => exact part_3205
  next => exact part_3209

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds7
