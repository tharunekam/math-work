module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3388_3797 : FrontierCandidates.empty deadline 6 16 (3797::3388::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3797::3388::reversedPrefix) [5129,5143,5152,5369,5395,5426,5541,5550,5612,5617,5634,5694,5703,5716,5720,5760,5764,5774,5792,5804,5813,5815,5817,5829,5847,5864,5912,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3388 : FrontierCandidates.empty deadline 7 15 (3388::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3388::reversedPrefix) [3797,3963,4020,4252,4460,4497,4499,4505,4526,4541,4553,4570,4630,4700,4720,4725,4734,4739,4743,4751,4756,4757,4765,4795,4798,4804,4808,4813,4822,4841,4844,4847,4880,4881,4886,4895,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3388_3797
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3389_3964 : FrontierCandidates.empty deadline 6 16 (3964::3389::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3964::3389::reversedPrefix) [5301,5315,5332,5384,5521,5539,5544,5562,5591,5635,5638,5644,5659,5695,5711,5717,5725,5741,5779,5811,5827,5845,5846,5860,5861,5872,5876,5889,5890,5911,5917,5925,5928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3389_4021 : FrontierCandidates.empty deadline 6 16 (4021::3389::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4021::3389::reversedPrefix) [5136,5159,5353,5426,5446,5578,5596,5619,5639,5664,5677,5695,5701,5729,5782,5785,5802,5827,5868,5888,5891,5902,5903,5911,5913,5915,5918,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3389 : FrontierCandidates.empty deadline 7 15 (3389::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3389::reversedPrefix) [3798,3964,4021,4253,4498,4504,4506,4527,4542,4554,4590,4631,4701,4721,4726,4735,4740,4744,4752,4757,4758,4766,4794,4796,4799,4805,4809,4814,4837,4842,4848,4881,4882,4896,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3389_3964
    next => exact part_3389_4021
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3403_3812 : FrontierCandidates.empty deadline 6 16 (3812::3403::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3812::3403::reversedPrefix) [5144,5172,5222,5441,5482,5520,5657,5658,5679,5698,5710,5725,5735,5746,5779,5804,5817,5827,5828,5857,5862,5865,5879,5890,5891,5903,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3403 : FrontierCandidates.empty deadline 7 15 (3403::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3403::reversedPrefix) [3812,3978,4514,4518,4520,4541,4556,4582,4604,4645,4715,4735,4749,4754,4763,4772,4780,4808,4810,4813,4819,4828,4837,4856,4859,4862,4896,4901,4910]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3403_3812
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3410_3819 : FrontierCandidates.empty deadline 6 16 (3819::3410::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3819::3410::reversedPrefix) [5151,5165,5174,5179,5187,5391,5448,5456,5490,5542,5574,5583,5599,5617,5656,5716,5738,5780,5783,5786,5815,5824,5827,5860,5864,5869,5891,5903,5908,5911,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3410_3985 : FrontierCandidates.empty deadline 6 16 (3985::3410::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3985::3410::reversedPrefix) [5322,5345,5353,5390,5405,5542,5565,5598,5614,5622,5628,5641,5656,5665,5680,5708,5711,5716,5738,5765,5783,5848,5864,5871,5891,5893,5903,5910,5932,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3410 : FrontierCandidates.empty deadline 7 15 (3410::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3410::reversedPrefix) [3819,3985,4042,4274,4482,4519,4521,4525,4527,4548,4563,4575,4592,4652,4722,4742,4747,4756,4761,4765,4770,4773,4778,4779,4787,4815,4817,4820,4826,4830,4835,4858,4863,4866,4869,4902,4903,4908,4917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3410_3819
    next => exact part_3410_3985
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3411_3820 : FrontierCandidates.empty deadline 6 16 (3820::3411::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3820::3411::reversedPrefix) [5152,5175,5180,5188,5418,5449,5490,5531,5561,5564,5573,5597,5642,5671,5706,5718,5726,5735,5739,5767,5783,5838,5861,5866,5873,5904]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3411 : FrontierCandidates.empty deadline 7 15 (3411::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3411::reversedPrefix) [3820,3867,3986,4043,4483,4520,4526,4564,4576,4590,4593,4612,4653,4723,4743,4762,4766,4771,4779,4780,4788,4816,4821,4827,4831,4845,4859,4870,4903,4904,4909,4918]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3411_3820
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3412_3821 : FrontierCandidates.empty deadline 6 16 (3821::3412::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3821::3412::reversedPrefix) [5153,5181,5189,5419,5491,5492,5529,5546,5562,5598,5601,5619,5631,5644,5658,5665,5672,5707,5740,5764,5768,5782,5784,5785,5790,5798,5828,5888,5912]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3412 : FrontierCandidates.empty deadline 7 15 (3412::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3412::reversedPrefix) [3821,4161,4276,4484,4523,4529,4550,4565,4591,4594,4613,4654,4724,4744,4749,4763,4767,4772,4775,4780,4781,4817,4819,4822,4828,4832,4837,4846,4860,4868,4871,4904,4905,4910,4919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3412_3821
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3413 : FrontierCandidates.empty deadline 7 15 (3413::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3413::reversedPrefix) [3988,4045,4162,4485,4524,4528,4530,4551,4566,4578,4592,4595,4655,4725,4745,4750,4759,4768,4773,4776,4781,4782,4790,4818,4820,4823,4829,4833,4847,4861,4866,4869,4872,4906,4911,4920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3417_3826 : FrontierCandidates.empty deadline 6 16 (3826::3417::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3826::3417::reversedPrefix) [5158,5172,5194,5236,5398,5424,5463,5496,5497,5522,5573,5603,5606,5641,5649,5670,5671,5724,5732,5749,5795,5807,5818,5822,5834,5841,5871,5875,5893,5898,5905,5917,5918,5922,5931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3417_3873 : FrontierCandidates.empty deadline 6 16 (3873::3417::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3873::3417::reversedPrefix) [5236,5329,5380,5474,5488,5498,5544,5547,5570,5584,5606,5650,5671,5692,5740,5764,5771,5772,5785,5786,5792,5808,5816,5829,5834,5844,5866,5888,5889,5919,5922,5923,5932]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3417_4049 : FrontierCandidates.empty deadline 6 16 (4049::3417::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4049::3417::reversedPrefix) [5158,5160,5164,5187,5381,5386,5409,5474,5497,5547,5556,5606,5621,5629,5647,5667,5692,5723,5772,5792,5829,5841,5871,5893,5894,5898,5916,5919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3417 : FrontierCandidates.empty deadline 7 15 (3417::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3417::reversedPrefix) [3826,3873,3992,4049,4166,4281,4526,4528,4555,4570,4596,4599,4618,4729,4749,4754,4763,4777,4780,4785,4822,4827,4833,4837,4842,4865,4870,4873,4909,4910,4915,4924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3417_3826
    next => exact part_3417_3873
    next => decide +kernel
    next => exact part_3417_4049
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys13 : List Nat := [3388,3389,3403,3410,3411,3412,3413,3417]

theorem holds13 : keys13.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys13,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3388
  next => exact part_3389
  next => exact part_3403
  next => exact part_3410
  next => exact part_3411
  next => exact part_3412
  next => exact part_3413
  next => exact part_3417

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds13
