module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_2704_3776 : FrontierCandidates.empty deadline 6 16 (3776::2704::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3776::2704::reversedPrefix) [5127,5192,5481,5502,5509,5519,5531,5546,5553,5568,5596,5602,5622,5643,5655,5739,5750,5757,5819,5821,5822,5847,5848,5856,5857,5872,5874,5892,5899]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2704_3819 : FrontierCandidates.empty deadline 6 16 (3819::2704::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3819::2704::reversedPrefix) [4451,4928,5061,5179,5376,5448,5524,5545,5583,5589,5596,5617,5663,5668,5686,5693,5713,5744,5747,5756,5814,5817,5857,5860,5864,5874,5886,5891,5897,5899,5911,5917,5922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2704_3905 : FrontierCandidates.empty deadline 6 16 (3905::2704::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3905::2704::reversedPrefix) [5265,5330,5397,5462,5610,5638,5689,5711,5731,5742,5754,5756,5768,5779,5787,5791,5804,5830,5842,5872,5886,5900,5913,5921]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2704_3946 : FrontierCandidates.empty deadline 6 16 (3946::2704::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (3946::2704::reversedPrefix) [4578,5061,5099,5128,5292,5309,5399,5573,5602,5679,5687,5689,5690,5693,5699,5723,5738,5744,5761,5792,5795,5813,5820,5823,5825,5840,5854,5872,5883,5913,5920,5923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2704_4050 : FrontierCandidates.empty deadline 6 16 (4050::2704::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 5 16 (4050::2704::reversedPrefix) [4459,5387,5466,5607,5648,5679,5687,5693,5720,5755,5761,5776,5805,5814,5820,5842,5856,5887,5894,5901,5913,5917]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2704 : FrontierCandidates.empty deadline 7 15 (2704::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (2704::reversedPrefix) [3776,3819,3905,3946,4041,4050,4064,4067,4072,4081,4120,4124,4157,4196,4202,4261,4286,4331,4333,4341,4347,4374,4409,4412,4415,4430,4437,4445,4447,4448,4451,4457,4459,4468,4474,4481,4488,4496,4502,4510,4519,4524,4530,4541,4548,4550,4553,4555,4558,4567,4578,4581,4583,4586,4590,4598,4603,4612,4629,4630,4632,4641,4667,4678,4681,4685,4699,4702,4712,4720,4724,4734,4742,4745,4747,4749,4750,4755,4757,4759,4763,4771,4773,4775,4776,4782,4784,4785,4788,4795,4796,4800,4802,4804,4806,4807,4810,4820,4826,4827,4831,4832,4833,4835,4838,4843,4847,4852,4853,4855,4857,4860,4868,4869,4871,4886,4892,4898,4902,4903,4910,4911,4914,4916,4917,4920,4923,4926,4928,4931,4937,4940,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_2704_3776
    next => exact part_2704_3819
    next => exact part_2704_3905
    next => exact part_2704_3946
    next => decide +kernel
    next => exact part_2704_4050
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys0 : List Nat := [2704]

theorem holds0 : keys0.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  next => exact part_2704

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds0
