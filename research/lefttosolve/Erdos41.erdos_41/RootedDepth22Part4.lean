module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3123_3698 : FrontierCandidates.empty deadline 6 16 (3698::3123::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3698::3123::reversedPrefix) [5058,5066,5103,5190,5335,5354,5359,5372,5378,5393,5468,5496,5542,5572,5580,5595,5611,5616,5623,5693,5719,5749,5794,5807,5880,5885,5892,5904,5905,5911,5931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123_3755 : FrontierCandidates.empty deadline 6 16 (3755::3123::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3755::3123::reversedPrefix) [4893,4997,5087,5092,5115,5253,5262,5353,5373,5380,5429,5435,5463,5519,5525,5623,5629,5637,5652,5673,5711,5719,5724,5748,5762,5763,5801,5805,5806,5839,5884,5885,5888,5900,5904,5911]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123_3872 : FrontierCandidates.empty deadline 6 16 (3872::3123::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3872::3123::reversedPrefix) [4736,5051,5204,5232,5279,5288,5470,5490,5509,5528,5533,5542,5546,5552,5580,5597,5625,5642,5668,5749,5754,5762,5764,5766,5769,5778,5790,5797,5807,5809,5839,5843,5893,5913]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123_4240 : FrontierCandidates.empty deadline 6 16 (4240::3123::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4240::3123::reversedPrefix) [5104,5378,5393,5441,5552,5572,5645,5693,5732,5786,5812,5838,5855,5883,5914]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123_4455 : FrontierCandidates.empty deadline 6 16 (4455::3123::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4455::3123::reversedPrefix) [4864,5087,5204,5319,5527,5572,5637,5792,5801,5823,5871,5911]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123 : FrontierCandidates.empty deadline 7 15 (3123::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3123::reversedPrefix) [3698,3755,3872,4195,4234,4238,4240,4261,4276,4324,4435,4455,4460,4469,4478,4483,4491,4492,4500,4528,4530,4533,4539,4543,4548,4576,4579,4616,4621,4630,4669,4695,4721,4724,4736,4738,4741,4748,4750,4752,4753,4760,4766,4779,4784,4793,4794,4797,4803,4817,4818,4820,4821,4826,4828,4831,4848,4864,4876,4878,4887,4893,4900,4907,4919,4921,4933,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3123_3698
    next => exact part_3123_3755
    next => exact part_3123_3872
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => exact part_3123_4240
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => exact part_3123_4455
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3141_3716 : FrontierCandidates.empty deadline 6 16 (3716::3141::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3716::3141::reversedPrefix) [5076,5084,5353,5372,5390,5396,5411,5439,5442,5463,5480,5486,5536,5602,5629,5634,5641,5663,5665,5677,5690,5749,5785,5794,5800,5804,5830,5843,5881,5908,5931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3141_3773 : FrontierCandidates.empty deadline 6 16 (3773::3141::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3773::3141::reversedPrefix) [4884,4888,4911,5133,5178,5198,5353,5398,5416,5429,5453,5499,5520,5543,5553,5554,5557,5641,5663,5665,5747,5766,5792,5794,5805,5816,5830,5865,5875,5912,5924,5931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3141_4252 : FrontierCandidates.empty deadline 6 16 (4252::3141::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4252::3141::reversedPrefix) [4884,5390,5494,5564,5598,5603,5612,5629,5677,5798,5913]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3141 : FrontierCandidates.empty deadline 7 15 (3141::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3141::reversedPrefix) [3716,3773,4213,4250,4252,4256,4258,4383,4453,4473,4487,4492,4496,4501,4504,4509,4518,4548,4551,4557,4561,4566,4575,4597,4600,4639,4648,4687,4721,4756,4766,4771,4778,4780,4784,4797,4802,4815,4821,4835,4836,4837,4839,4844,4846,4849,4852,4864,4866,4867,4872,4874,4884,4888,4894,4896,4905,4910,4911,4918,4921,4922,4925,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3141_3716
    next => exact part_3141_3773
    next => decide +kernel
    next => decide +kernel
    next => exact part_3141_4252
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys4 : List Nat := [3123,3141]

theorem holds4 : keys4.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  next => exact part_3123
  next => exact part_3141

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds4
