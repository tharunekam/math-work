module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3750 : FrontierCandidates.empty deadline 7 15 (3750::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3750::reversedPrefix) [4206,4325,4382,4499,4822,4859,4861,4865,4867,4888,4903,4915,4929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3751 : FrontierCandidates.empty deadline 7 15 (3751::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3751::reversedPrefix) [4207,4326,4383,4500,4823,4860,4862,4866,4868,4889,4904]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3752 : FrontierCandidates.empty deadline 7 15 (3752::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3752::reversedPrefix) [4161,4208,4327,4384,4501,4616,4824,4861,4863,4867,4869,4890,4905,4917,4934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3753 : FrontierCandidates.empty deadline 7 15 (3753::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3753::reversedPrefix) [4162,4209,4328,4385,4502,4617,4825,4862,4864,4868,4870,4891,4906,4918,4932,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3754 : FrontierCandidates.empty deadline 7 15 (3754::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3754::reversedPrefix) [4163,4210,4329,4386,4503,4618,4826,4863,4865,4869,4871,4892,4907,4919,4933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3755 : FrontierCandidates.empty deadline 7 15 (3755::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3755::reversedPrefix) [4164,4211,4330,4619,4827,4864,4866,4870,4872,4893,4908,4934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3758 : FrontierCandidates.empty deadline 7 15 (3758::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3758::reversedPrefix) [4167,4214,4333,4507,4830,4867,4869,4873,4875,4896,4911,4937,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3760 : FrontierCandidates.empty deadline 7 15 (3760::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3760::reversedPrefix) [4169,4216,4335,4509,4624,4832,4869,4871,4875,4877,4898,4913,4925,4939,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3762 : FrontierCandidates.empty deadline 7 15 (3762::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3762::reversedPrefix) [4171,4218,4337,4511,4626,4834,4871,4873,4877,4879,4900,4915,4927,4941,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3768 : FrontierCandidates.empty deadline 7 15 (3768::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3768::reversedPrefix) [4224,4343,4400,4517,4632,4840,4877,4879,4883,4885,4906,4921,4933,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3769 : FrontierCandidates.empty deadline 7 15 (3769::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3769::reversedPrefix) [4178,4225,4344,4401,4518,4633,4841,4878,4880,4884,4886,4907,4922,4934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3772 : FrontierCandidates.empty deadline 7 15 (3772::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3772::reversedPrefix) [4181,4228,4347,4404,4521,4636,4844,4881,4883,4887,4889,4910,4925,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3773 : FrontierCandidates.empty deadline 7 15 (3773::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3773::reversedPrefix) [4182,4229,4348,4405,4522,4637,4845,4882,4884,4888,4890,4911,4926,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3776 : FrontierCandidates.empty deadline 7 15 (3776::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3776::reversedPrefix) [4185,4232,4351,4408,4525,4640,4848,4885,4887,4891,4893,4914,4929,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3778 : FrontierCandidates.empty deadline 7 15 (3778::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3778::reversedPrefix) [4187,4234,4410,4527,4642,4850,4887,4889,4893,4895,4916,4931,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3779 : FrontierCandidates.empty deadline 7 15 (3779::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3779::reversedPrefix) [4188,4235,4354,4411,4528,4643,4851,4888,4890,4894,4896,4917,4932,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3781 : FrontierCandidates.empty deadline 7 15 (3781::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3781::reversedPrefix) [4190,4237,4356,4413,4530,4645,4853,4890,4892,4896,4898,4919,4934,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3784 : FrontierCandidates.empty deadline 7 15 (3784::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3784::reversedPrefix) [4193,4240,4359,4416,4533,4648,4856,4895,4899,4901,4922,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3785 : FrontierCandidates.empty deadline 7 15 (3785::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3785::reversedPrefix) [4194,4241,4417,4649,4857,4894,4896,4900,4902,4923,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3788 : FrontierCandidates.empty deadline 7 15 (3788::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3788::reversedPrefix) [4197,4244,4363,4420,4537,4652,4860,4897,4903,4905,4926,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3789 : FrontierCandidates.empty deadline 7 15 (3789::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3789::reversedPrefix) [4198,4245,4364,4538,4653,4861,4898,4900,4904,4906,4927,4942]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3790 : FrontierCandidates.empty deadline 7 15 (3790::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3790::reversedPrefix) [4199,4246,4422,4539,4654,4862,4899,4901,4905,4907,4928,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3791 : FrontierCandidates.empty deadline 7 15 (3791::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3791::reversedPrefix) [4200,4247,4366,4423,4540,4655,4863,4900,4902,4906,4908,4929,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3793 : FrontierCandidates.empty deadline 7 15 (3793::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3793::reversedPrefix) [4202,4249,4368,4542,4657,4865,4902,4904,4908,4910,4931,4946]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3795 : FrontierCandidates.empty deadline 7 15 (3795::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3795::reversedPrefix) [4204,4251,4370,4544,4867,4904,4906,4910,4912,4933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3796 : FrontierCandidates.empty deadline 7 15 (3796::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3796::reversedPrefix) [4205,4252,4371,4545,4868,4905,4907,4913,4934]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3797 : FrontierCandidates.empty deadline 7 15 (3797::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3797::reversedPrefix) [4206,4253,4661,4869,4906,4908,4912,4914,4935]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3798 : FrontierCandidates.empty deadline 7 15 (3798::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3798::reversedPrefix) [4207,4254,4373,4430,4662,4870,4907,4909,4913,4915,4936]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3799 : FrontierCandidates.empty deadline 7 15 (3799::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3799::reversedPrefix) [4208,4255,4374,4431,4548,4663,4871,4908,4910,4914,4916,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3802 : FrontierCandidates.empty deadline 7 15 (3802::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3802::reversedPrefix) [4211,4258,4434,4551,4666,4874,4911,4913,4917,4919,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3805 : FrontierCandidates.empty deadline 7 15 (3805::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3805::reversedPrefix) [4214,4261,4380,4437,4554,4669,4877,4914,4916,4920,4922,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3809 : FrontierCandidates.empty deadline 7 15 (3809::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3809::reversedPrefix) [4218,4384,4441,4558,4673,4918,4920,4924,4926,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3810 : FrontierCandidates.empty deadline 7 15 (3810::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3810::reversedPrefix) [4219,4266,4385,4442,4559,4674,4882,4919,4921,4925,4927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys22 : List Nat := [3750,3751,3752,3753,3754,3755,3758,3760,3762,3768,3769,3772,3773,3776,3778,3779,3781,3784,3785,3788,3789,3790,3791,3793,3795,3796,3797,3798,3799,3802,3805,3809,3810]

theorem holds22 : keys22.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys22,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3750
  next => exact part_3751
  next => exact part_3752
  next => exact part_3753
  next => exact part_3754
  next => exact part_3755
  next => exact part_3758
  next => exact part_3760
  next => exact part_3762
  next => exact part_3768
  next => exact part_3769
  next => exact part_3772
  next => exact part_3773
  next => exact part_3776
  next => exact part_3778
  next => exact part_3779
  next => exact part_3781
  next => exact part_3784
  next => exact part_3785
  next => exact part_3788
  next => exact part_3789
  next => exact part_3790
  next => exact part_3791
  next => exact part_3793
  next => exact part_3795
  next => exact part_3796
  next => exact part_3797
  next => exact part_3798
  next => exact part_3799
  next => exact part_3802
  next => exact part_3805
  next => exact part_3809
  next => exact part_3810

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds22
