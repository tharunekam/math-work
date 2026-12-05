module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3448_3904 : FrontierCandidates.empty deadline 6 16 (3904::3448::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3904::3448::reversedPrefix) [5267,5311,5360,5411,5529,5575,5578,5584,5601,5647,5673,5684,5730,5758,5771,5802,5819,5839,5841,5847,5871,5896,5919,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3448_4023 : FrontierCandidates.empty deadline 6 16 (4023::3448::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4023::3448::reversedPrefix) [5374,5383,5391,5515,5580,5652,5660,5679,5691,5693,5694,5703,5718,5766,5770,5776,5784,5787,5800,5803,5815,5829,5843,5849,5870,5897,5913,5920,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3448_4080 : FrontierCandidates.empty deadline 6 16 (4080::3448::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4080::3448::reversedPrefix) [5189,5191,5195,5218,5322,5440,5485,5505,5528,5536,5539,5578,5655,5660,5698,5705,5754,5774,5776,5777,5803,5813,5821,5823,5824,5841,5849,5902,5903,5906,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3448 : FrontierCandidates.empty deadline 7 15 (3448::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3448::reversedPrefix) [3904,4023,4080,4197,4312,4520,4557,4559,4563,4586,4601,4613,4627,4649,4760,4780,4794,4799,4803,4808,4811,4816,4817,4825,4853,4855,4858,4864,4873,4896,4901,4904,4907,4940,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3448_3904
    next => exact part_3448_4023
    next => exact part_3448_4080
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3452 : FrontierCandidates.empty deadline 7 15 (3452::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3452::reversedPrefix) [4027,4201,4316,4524,4561,4563,4567,4590,4605,4617,4653,4764,4784,4789,4798,4803,4807,4812,4815,4820,4821,4829,4857,4859,4862,4868,4872,4886,4908,4911,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3455_3911 : FrontierCandidates.empty deadline 6 16 (3911::3455::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3911::3455::reversedPrefix) [5153,5274,5404,5418,5493,5512,5572,5585,5605,5619,5622,5637,5688,5691,5709,5730,5731,5848,5927,5930,5931]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3455 : FrontierCandidates.empty deadline 7 15 (3455::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3455::reversedPrefix) [3911,4204,4319,4527,4564,4566,4570,4608,4620,4767,4787,4792,4801,4806,4810,4815,4818,4823,4832,4860,4865,4871,4880,4889,4903,4908,4911,4914,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3455_3911
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3456 : FrontierCandidates.empty deadline 7 15 (3456::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3456::reversedPrefix) [4031,4088,4205,4528,4565,4567,4573,4594,4621,4635,4638,4657,4768,4788,4793,4802,4807,4811,4816,4819,4824,4825,4833,4861,4863,4866,4876,4881,4890,4904,4909,4912,4915]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3457 : FrontierCandidates.empty deadline 7 15 (3457::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3457::reversedPrefix) [3913,4206,4529,4566,4574,4595,4639,4658,4699,4769,4794,4808,4812,4817,4825,4826,4834,4862,4864,4867,4873,4877,4882,4891,4905,4913,4916]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3458 : FrontierCandidates.empty deadline 7 15 (3458::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3458::reversedPrefix) [3914,4090,4207,4530,4567,4569,4573,4575,4596,4623,4637,4640,4700,4770,4790,4795,4809,4813,4818,4821,4826,4827,4835,4863,4865,4874,4878,4883,4892,4911,4917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3462_4094 : FrontierCandidates.empty deadline 6 16 (4094::3462::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4094::3462::reversedPrefix) [5203,5209,5426,5499,5519,5553,5592,5651,5666,5669,5674,5712,5719,5737,5768,5774,5802,5805,5820,5841,5875]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3462 : FrontierCandidates.empty deadline 7 15 (3462::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3462::reversedPrefix) [4037,4094,4211,4326,4573,4579,4600,4641,4644,4663,4704,4774,4794,4808,4817,4822,4825,4831,4839,4867,4869,4872,4878,4882,4887,4915,4918,4921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3462_4094
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3463 : FrontierCandidates.empty deadline 7 15 (3463::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3463::reversedPrefix) [3872,3919,4038,4095,4212,4327,4535,4574,4578,4580,4601,4616,4628,4642,4645,4664,4775,4795,4800,4809,4823,4826,4831,4868,4870,4873,4879,4883,4888,4911,4919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3464_3873 : FrontierCandidates.empty deadline 6 16 (3873::3464::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3873::3464::reversedPrefix) [5205,5219,5228,5233,5241,5510,5544,5567,5569,5570,5581,5584,5596,5598,5626,5637,5650,5679,5693,5695,5752,5762,5779,5786,5807,5820,5829,5834,5865,5868,5888,5889,5891,5923,5926]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3464_3920 : FrontierCandidates.empty deadline 6 16 (3920::3464::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3920::3464::reversedPrefix) [5327,5354,5427,5521,5533,5535,5581,5591,5615,5623,5645,5663,5689,5697,5700,5740,5765,5771,5790,5802,5809,5845,5889,5891,5912,5915]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3464 : FrontierCandidates.empty deadline 7 15 (3464::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3464::reversedPrefix) [3873,3920,4213,4328,4536,4573,4575,4579,4581,4602,4617,4629,4643,4665,4706,4776,4796,4801,4810,4815,4819,4824,4827,4832,4833,4841,4869,4871,4874,4884,4889,4898,4912,4917,4920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3464_3873
    next => exact part_3464_3920
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3478 : FrontierCandidates.empty deadline 7 15 (3478::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3478::reversedPrefix) [3934,4053,4110,4227,4550,4587,4595,4616,4631,4643,4657,4679,4720,4790,4810,4815,4824,4829,4833,4838,4841,4846,4847,4855,4883,4885,4888,4898,4903,4912,4926,4931,4934,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3479 : FrontierCandidates.empty deadline 7 15 (3479::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3479::reversedPrefix) [3888,3935,4054,4111,4228,4343,4551,4588,4590,4594,4596,4617,4632,4644,4721,4791,4811,4816,4825,4830,4839,4842,4848,4856,4886,4889,4895,4899,4904,4913,4927,4932,4935,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3481 : FrontierCandidates.empty deadline 7 15 (3481::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3481::reversedPrefix) [3937,4230,4553,4590,4592,4596,4598,4619,4663,4682,4723,4793,4813,4818,4827,4832,4836,4841,4844,4849,4858,4886,4891,4901,4906,4915,4929,4937,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys15 : List Nat := [3448,3452,3455,3456,3457,3458,3462,3463,3464,3478,3479,3481]

theorem holds15 : keys15.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys15,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3448
  next => exact part_3452
  next => exact part_3455
  next => exact part_3456
  next => exact part_3457
  next => exact part_3458
  next => exact part_3462
  next => exact part_3463
  next => exact part_3464
  next => exact part_3478
  next => exact part_3479
  next => exact part_3481

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds15
