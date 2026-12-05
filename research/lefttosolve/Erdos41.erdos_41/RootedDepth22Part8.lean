module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3222_3797 : FrontierCandidates.empty deadline 6 16 (3797::3222::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3797::3222::reversedPrefix) [5134,5165,5217,5289,5372,5377,5468,5477,5544,5558,5561,5574,5577,5589,5595,5603,5612,5617,5642,5644,5648,5651,5694,5703,5746,5771,5817,5827,5840,5850,5852,5866,5888,5889,5893,5911,5917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3222_3971 : FrontierCandidates.empty deadline 6 16 (3971::3222::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3971::3222::reversedPrefix) [5303,5322,5387,5464,5528,5546,5551,5614,5651,5714,5735,5748,5767,5818,5820,5822,5824,5825,5838,5840,5842,5852,5863,5867,5869,5883,5905]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3222 : FrontierCandidates.empty deadline 7 15 (3222::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3222::reversedPrefix) [3797,3971,4086,4294,4331,4337,4339,4375,4401,4423,4464,4554,4559,4573,4585,4590,4591,4599,4629,4638,4642,4647,4670,4675,4681,4714,4715,4720,4729,4768,4779,4797,4802,4804,4849,4859,4861,4865,4883,4893,4896,4902,4918,4919,4920,4925,4927,4933,4945,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3222_3797
    next => exact part_3222_3971
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3234_3809 : FrontierCandidates.empty deadline 6 16 (3809::3234::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3809::3234::reversedPrefix) [5160,5229,5535,5562,5579,5601,5607,5615,5628,5629,5688,5690,5706,5722,5727,5770,5804,5817,5830,5841,5859,5864,5876,5887,5915]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3234 : FrontierCandidates.empty deadline 7 15 (3234::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3234::reversedPrefix) [3809,3983,4306,4349,4351,4413,4416,4435,4476,4566,4585,4594,4597,4639,4641,4644,4650,4654,4682,4687,4726,4727,4732,4741,4791,4806,4835,4852,4863,4873,4895,4908,4929,4932,4937,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3234_3809
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3240_3696 : FrontierCandidates.empty deadline 6 16 (3696::3240::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3696::3240::reversedPrefix) [5059,5130,5189,5278,5311,5321,5376,5443,5515,5522,5547,5563,5578,5590,5615,5663,5716,5734,5741,5753,5767,5780,5784,5798,5810,5815,5816,5819,5824,5835,5842,5861,5888,5899,5902,5923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3240_3872 : FrontierCandidates.empty deadline 6 16 (3872::3240::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3872::3240::reversedPrefix) [4981,4983,5114,5232,5328,5331,5370,5379,5497,5605,5613,5615,5616,5653,5656,5664,5721,5739,5741,5746,5753,5762,5764,5766,5780,5821,5839,5887,5892,5910,5925,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3240_3989 : FrontierCandidates.empty deadline 6 16 (3989::3240::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3989::3240::reversedPrefix) [4853,5168,5321,5340,5349,5399,5564,5569,5587,5614,5616,5650,5722,5766,5815,5835,5842,5843,5856,5857,5858,5859,5860,5863,5868,5871,5878,5879,5888,5902,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3240_4104 : FrontierCandidates.empty deadline 6 16 (4104::3240::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4104::3240::reversedPrefix) [4853,5286,5455,5464,5467,5481,5524,5529,5560,5563,5596,5597,5650,5676,5702,5731,5734,5784,5798,5827,5847,5848,5859,5888,5902,5910,5919,5923,5924,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3240 : FrontierCandidates.empty deadline 7 15 (3240::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3240::reversedPrefix) [3696,3872,3989,4104,4312,4349,4351,4357,4378,4393,4405,4419,4422,4441,4482,4552,4586,4591,4595,4600,4603,4608,4609,4617,4650,4665,4674,4688,4699,4732,4733,4738,4747,4786,4812,4815,4820,4822,4838,4853,4855,4865,4867,4870,4879,4896,4901,4908,4920,4934,4935,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3240_3696
    next => exact part_3240_3872
    next => exact part_3240_3989
    next => exact part_3240_4104
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3246_3821 : FrontierCandidates.empty deadline 6 16 (3821::3246::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3821::3246::reversedPrefix) [5241,5313,5396,5450,5492,5516,5565,5574,5582,5619,5643,5665,5717,5734,5746,5826,5841,5842,5851,5854,5862,5871,5872,5880,5888,5899,5910,5919,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3246_3878 : FrontierCandidates.empty deadline 6 16 (3878::3246::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3878::3246::reversedPrefix) [4987,4989,4993,5210,5326,5337,5376,5450,5496,5534,5552,5574,5619,5621,5622,5625,5639,5642,5704,5774,5786,5791,5812,5841,5842,5873,5883,5885,5898,5899,5911,5919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3246 : FrontierCandidates.empty deadline 7 15 (3246::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3246::reversedPrefix) [3702,3821,3878,3995,4110,4318,4355,4357,4361,4363,4411,4447,4558,4578,4583,4592,4597,4601,4606,4609,4623,4651,4662,4666,4699,4702,4705,4738,4739,4744,4753,4792,4818,4821,4859,4861,4864,4873,4875,4876,4902,4907,4916,4917,4920,4941,4942,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3246_3821
    next => exact part_3246_3878
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys8 : List Nat := [3222,3234,3240,3246]

theorem holds8 : keys8.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys8,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact part_3222
  next => exact part_3234
  next => exact part_3240
  next => exact part_3246

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds8
