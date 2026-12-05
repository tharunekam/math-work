module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_2898_3647 : FrontierCandidates.empty deadline 6 16 (3647::2898::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3647::2898::reversedPrefix) [5054,5057,5100,5140,5204,5390,5411,5427,5431,5443,5498,5543,5565,5566,5590,5594,5600,5614,5616,5680,5684,5718,5743,5781,5843,5845,5857,5865,5886,5907,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2898_3762 : FrontierCandidates.empty deadline 6 16 (3762::2898::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3762::2898::reversedPrefix) [4879,5130,5218,5255,5308,5392,5418,5542,5543,5585,5660,5661,5680,5705,5743,5777,5781,5811,5819,5842,5843,5850,5867,5881,5882,5898,5906,5907,5910,5926]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2898 : FrontierCandidates.empty deadline 7 15 (2898::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (2898::reversedPrefix) [3647,3762,3970,4015,4080,4099,4140,4210,4235,4249,4266,4314,4332,4351,4354,4357,4405,4444,4455,4470,4478,4480,4513,4516,4523,4528,4535,4541,4554,4559,4569,4593,4594,4595,4596,4601,4603,4609,4629,4631,4639,4641,4642,4645,4653,4662,4675,4678,4679,4682,4713,4718,4720,4721,4724,4735,4743,4747,4749,4769,4779,4780,4784,4794,4796,4797,4806,4813,4816,4817,4821,4824,4833,4835,4841,4845,4847,4851,4859,4862,4865,4867,4869,4878,4879,4890,4893,4894,4896,4903,4906,4913,4917,4918,4928,4930,4931,4935,4936,4941,4943,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_2898_3647
    next => exact part_2898_3762
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_2926_3335 : FrontierCandidates.empty deadline 6 16 (3335::2926::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3335::2926::reversedPrefix) [4667,4703,5076,5157,5179,5214,5282,5304,5312,5315,5424,5465,5483,5522,5533,5560,5566,5653,5654,5657,5691,5696,5710,5734,5736,5739,5833]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2926_3501 : FrontierCandidates.empty deadline 6 16 (3501::2926::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3501::2926::reversedPrefix) [4838,4852,4869,4921,5076,5172,5196,5232,5245,5248,5271,5297,5299,5346,5355,5364,5400,5413,5517,5521,5554,5560,5572,5618,5649,5651,5656,5711,5745,5761,5782,5786,5820,5833,5846,5872,5887,5901,5917,5921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2926_3675 : FrontierCandidates.empty deadline 6 16 (3675::2926::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3675::2926::reversedPrefix) [5043,5085,5168,5232,5250,5355,5398,5400,5401,5418,5445,5467,5528,5554,5587,5618,5622,5624,5655,5656,5667,5670,5708,5718,5734,5837,5887,5899,5913,5917,5921,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2926 : FrontierCandidates.empty deadline 7 15 (2926::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (2926::reversedPrefix) [3335,3501,3675,4037,4041,4043,4064,4079,4105,4127,4168,4238,4258,4294,4295,4333,4336,4351,4385,4418,4419,4483,4501,4506,4508,4527,4539,4544,4565,4569,4587,4594,4597,4606,4621,4623,4624,4629,4631,4649,4651,4652,4657,4667,4669,4670,4673,4687,4695,4703,4710,4718,4722,4724,4732,4736,4741,4746,4748,4770,4771,4775,4777,4779,4780,4789,4795,4796,4797,4803,4805,4812,4815,4818,4825,4834,4838,4839,4852,4861,4863,4869,4873,4875,4887,4889,4893,4895,4897,4903,4906,4907,4918,4919,4921,4934,4941,4942,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_2926_3335
    next => exact part_2926_3501
    next => exact part_2926_3675
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys1 : List Nat := [2898,2926]

theorem holds1 : keys1.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys1,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  next => exact part_2898
  next => exact part_2926

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds1
