module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3146_3721 : FrontierCandidates.empty deadline 6 16 (3721::3146::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3721::3146::reversedPrefix) [5058,5072,5089,5126,5141,5278,5382,5392,5395,5416,5452,5465,5474,5517,5543,5565,5618,5633,5639,5644,5647,5685,5737,5741,5766,5810,5812,5840,5841,5853,5906,5923,5931,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3146_3778 : FrontierCandidates.empty deadline 6 16 (3778::3146::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3778::3146::reversedPrefix) [4887,5110,5138,5183,5237,5421,5434,5452,5475,5504,5558,5629,5641,5675,5704,5741,5755,5770,5776,5786,5794,5808,5810,5815,5849,5869,5931,5934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3146 : FrontierCandidates.empty deadline 7 15 (3146::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3146::reversedPrefix) [3721,3778,3895,4255,4261,4284,4311,4325,4328,4347,4388,4458,4478,4483,4492,4497,4501,4506,4514,4515,4523,4551,4553,4556,4562,4566,4580,4594,4605,4639,4653,4703,4718,4744,4747,4759,4761,4773,4775,4776,4785,4789,4802,4807,4817,4820,4840,4841,4843,4844,4849,4854,4857,4871,4872,4877,4887,4889,4890,4899,4901,4910,4915,4923,4926,4927,4942,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3146_3721
    next => exact part_3146_3778
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3148_3604 : FrontierCandidates.empty deadline 6 16 (3604::3148::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3604::3148::reversedPrefix) [4967,5111,5219,5278,5307,5335,5337,5347,5351,5381,5384,5423,5472,5474,5503,5529,5532,5547,5567,5568,5573,5596,5602,5675,5692,5718,5726,5739,5763,5769,5791,5792,5798,5806,5819,5842,5853,5862,5864,5879,5892,5922,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3148_4259 : FrontierCandidates.empty deadline 6 16 (4259::3148::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4259::3148::reversedPrefix) [4891,5571,5596,5605,5619,5622,5664,5675,5684,5766,5805,5857,5888,5889,5930,5933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3148 : FrontierCandidates.empty deadline 7 15 (3148::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3148::reversedPrefix) [3604,4257,4259,4327,4330,4349,4460,4480,4485,4494,4499,4503,4508,4511,4516,4517,4525,4553,4555,4564,4573,4596,4601,4640,4641,4655,4723,4728,4746,4749,4763,4766,4777,4778,4785,4791,4804,4816,4819,4822,4842,4843,4844,4845,4851,4853,4859,4871,4879,4881,4889,4891,4892,4895,4901,4903,4909,4912,4918,4925,4928,4929,4932,4940,4944,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3148_3604
    next => decide +kernel
    next => exact part_3148_4259
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3164_3573 : FrontierCandidates.empty deadline 6 16 (3573::3164::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3573::3164::reversedPrefix) [4919,4941,4983,5243,5244,5326,5328,5350,5353,5379,5410,5419,5479,5488,5529,5569,5578,5589,5622,5664,5665,5690,5721,5780,5788,5789,5791,5817,5822,5834,5862,5884,5888,5896,5905,5920,5921,5927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3164_3796 : FrontierCandidates.empty deadline 6 16 (3796::3164::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3796::3164::reversedPrefix) [4907,4934,5038,5128,5133,5201,5244,5252,5255,5452,5470,5504,5507,5529,5540,5566,5615,5619,5622,5665,5677,5678,5702,5709,5773,5791,5792,5801,5812,5845,5846,5851,5876,5884,5885,5887,5888,5905]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3164_3913 : FrontierCandidates.empty deadline 6 16 (3913::3164::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3913::3164::reversedPrefix) [5092,5245,5281,5323,5329,5488,5552,5569,5587,5618,5683,5690,5693,5705,5709,5767,5787,5795,5831,5836,5848,5860,5874,5894,5911,5920,5929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3164_4275 : FrontierCandidates.empty deadline 6 16 (4275::3164::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4275::3164::reversedPrefix) [4907,5413,5428,5440,5517,5587,5612,5626,5680,5709,5734,5767,5850,5888,5893]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3164 : FrontierCandidates.empty deadline 7 15 (3164::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3164::reversedPrefix) [3573,3796,3913,4236,4273,4275,4281,4317,4329,4343,4406,4476,4496,4501,4510,4515,4519,4527,4533,4541,4569,4574,4580,4584,4598,4612,4617,4620,4623,4657,4710,4739,4777,4782,4789,4803,4820,4825,4832,4834,4835,4838,4859,4861,4867,4869,4872,4875,4889,4890,4895,4897,4907,4908,4911,4917,4919,4925,4933,4934,4941,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3164_3573
    next => exact part_3164_3796
    next => exact part_3164_3913
    next => decide +kernel
    next => decide +kernel
    next => exact part_3164_4275
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3167_3623 : FrontierCandidates.empty deadline 6 16 (3623::3167::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3623::3167::reversedPrefix) [4865,5079,5294,5297,5318,5334,5354,5356,5366,5512,5517,5535,5541,5546,5551,5570,5584,5621,5638,5660,5669,5673,5707,5728,5742,5764,5807,5812,5829,5830,5836,5842,5887,5890,5893,5930]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3167 : FrontierCandidates.empty deadline 7 15 (3167::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3167::reversedPrefix) [3623,3916,4239,4276,4278,4282,4284,4332,4349,4368,4409,4479,4504,4513,4518,4527,4535,4536,4544,4583,4587,4592,4601,4623,4626,4665,4674,4724,4739,4749,4792,4804,4810,4823,4828,4835,4837,4838,4841,4862,4865,4870,4872,4875,4878,4892,4898,4900,4908,4910,4914,4920,4928,4931,4936,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3167_3623
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys5 : List Nat := [3146,3148,3164,3167]

theorem holds5 : keys5.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys5,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact part_3146
  next => exact part_3148
  next => exact part_3164
  next => exact part_3167

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds5
