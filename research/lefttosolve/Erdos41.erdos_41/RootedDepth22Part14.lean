module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3419_4283 : FrontierCandidates.empty deadline 6 16 (4283::3419::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4283::3419::reversedPrefix) [5032,5400,5465,5525,5615,5638,5643,5646,5651,5652,5660,5708,5717,5739,5742,5775,5855,5881,5884,5901,5920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3419 : FrontierCandidates.empty deadline 7 15 (3419::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3419::reversedPrefix) [4168,4283,4491,4528,4530,4536,4557,4584,4598,4601,4620,4661,4731,4751,4756,4765,4770,4774,4779,4782,4787,4788,4796,4826,4829,4835,4839,4844,4853,4867,4872,4875,4878,4911,4912,4926]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3419_4283
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3420_3876 : FrontierCandidates.empty deadline 6 16 (3876::3420::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3876::3420::reversedPrefix) [5239,5332,5383,5477,5489,5501,5550,5601,5609,5619,5645,5653,5656,5674,5702,5721,5746,5765,5770,5791,5840,5847,5868,5881,5891,5892,5895,5908,5914,5925]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3420 : FrontierCandidates.empty deadline 7 15 (3420::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3420::reversedPrefix) [3876,3995,4169,4492,4529,4535,4558,4573,4585,4599,4602,4621,4752,4757,4771,4780,4783,4788,4789,4797,4825,4840,4845,4868,4873,4876,4879,4912,4913,4918,4927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3420_3876
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3429_3885 : FrontierCandidates.empty deadline 6 16 (3885::3429::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3885::3429::reversedPrefix) [5127,5319,5341,5378,5498,5500,5546,5579,5580,5593,5596,5610,5611,5616,5632,5739,5783,5797,5798,5803,5810,5819,5832,5862,5865,5878,5880,5883,5890,5900]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3429_4061 : FrontierCandidates.empty deadline 6 16 (4061::3429::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4061::3429::reversedPrefix) [5176,5303,5393,5398,5421,5517,5520,5568,5633,5636,5641,5679,5704,5717,5741,5757,5786,5853,5880,5884,5905,5910,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3429 : FrontierCandidates.empty deadline 7 15 (3429::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3429::reversedPrefix) [3885,4004,4061,4178,4293,4501,4538,4540,4544,4567,4582,4594,4608,4630,4741,4761,4766,4775,4780,4789,4797,4798,4806,4834,4836,4839,4849,4863,4877,4885,4888,4921,4922,4936]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3429_3885
    next => decide +kernel
    next => exact part_3429_4061
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3433 : FrontierCandidates.empty deadline 7 15 (3433::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3433::reversedPrefix) [3842,4065,4182,4505,4542,4544,4548,4550,4586,4598,4612,4675,4745,4770,4779,4784,4788,4793,4796,4802,4810,4840,4843,4849,4858,4867,4881,4886,4889,4892,4925,4931,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3434_4066 : FrontierCandidates.empty deadline 6 16 (4066::3434::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4066::3434::reversedPrefix) [5181,5308,5403,5491,5522,5573,5641,5646,5684,5709,5746,5774,5791,5792,5813,5872,5885,5888,5892,5910,5915,5917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3434 : FrontierCandidates.empty deadline 7 15 (3434::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3434::reversedPrefix) [4066,4183,4298,4506,4543,4545,4549,4587,4599,4613,4635,4676,4746,4766,4771,4780,4785,4789,4797,4811,4844,4850,4859,4868,4887,4890,4893,4927,4932,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3434_4066
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3436_3892 : FrontierCandidates.empty deadline 6 16 (3892::3436::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3892::3436::reversedPrefix) [5255,5326,5348,5474,5505,5507,5517,5586,5589,5617,5623,5625,5746,5760,5789,5810,5811,5815,5817,5835,5856,5859,5872,5897,5907,5911,5912,5924]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3436_4011 : FrontierCandidates.empty deadline 6 16 (4011::3436::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4011::3436::reversedPrefix) [5348,5362,5371,5379,5416,5503,5586,5624,5638,5667,5679,5685,5706,5734,5737,5742,5764,5791,5809,5817,5830,5833,5858,5892,5901,5917,5923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3436 : FrontierCandidates.empty deadline 7 15 (3436::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3436::reversedPrefix) [3892,4011,4068,4185,4508,4545,4547,4551,4553,4574,4601,4618,4637,4678,4748,4768,4773,4782,4787,4791,4796,4799,4804,4805,4813,4841,4846,4852,4856,4861,4870,4892,4895,4928,4929,4934,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3436_3892
    next => exact part_3436_4011
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3440_4015 : FrontierCandidates.empty deadline 6 16 (4015::3440::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4015::3440::reversedPrefix) [5375,5383,5435,5507,5572,5644,5652,5658,5685,5686,5710,5746,5758,5768,5776,5779,5795,5813,5838,5841,5866,5878,5897,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3440 : FrontierCandidates.empty deadline 7 15 (3440::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3440::reversedPrefix) [4015,4072,4189,4512,4551,4555,4557,4578,4593,4605,4619,4641,4682,4752,4777,4791,4795,4800,4803,4808,4809,4817,4847,4850,4856,4860,4865,4874,4888,4893,4896,4899,4932,4933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3440_4015
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3443 : FrontierCandidates.empty deadline 7 15 (3443::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3443::reversedPrefix) [4192,4307,4515,4554,4558,4560,4581,4596,4625,4644,4755,4789,4794,4798,4803,4806,4811,4848,4850,4853,4863,4868,4877,4891,4896,4899,4902,4935,4936,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3445_3854 : FrontierCandidates.empty deadline 6 16 (3854::3445::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3854::3445::reversedPrefix) [5186,5209,5214,5426,5452,5483,5525,5551,5565,5577,5595,5664,5669,5674,5677,5705,5743,5751,5752,5760,5769,5773,5788,5817,5818,5834,5835,5850,5874]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3445 : FrontierCandidates.empty deadline 7 15 (3445::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3445::reversedPrefix) [3854,4020,4194,4309,4517,4554,4560,4562,4583,4598,4610,4627,4687,4757,4777,4791,4800,4805,4808,4813,4814,4822,4852,4865,4870,4879,4893,4898,4901,4937,4938,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3445_3854
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3447 : FrontierCandidates.empty deadline 7 15 (3447::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3447::reversedPrefix) [4022,4079,4196,4311,4519,4556,4558,4562,4564,4612,4626,4629,4648,4689,4759,4779,4784,4793,4798,4802,4807,4810,4815,4816,4824,4852,4857,4863,4872,4895,4900,4903,4940,4945]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys14 : List Nat := [3419,3420,3429,3433,3434,3436,3440,3443,3445,3447]

theorem holds14 : keys14.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys14,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3419
  next => exact part_3420
  next => exact part_3429
  next => exact part_3433
  next => exact part_3434
  next => exact part_3436
  next => exact part_3440
  next => exact part_3443
  next => exact part_3445
  next => exact part_3447

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds14
