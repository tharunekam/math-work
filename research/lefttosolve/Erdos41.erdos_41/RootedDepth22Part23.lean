module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3811 : FrontierCandidates.empty deadline 7 15 (3811::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3811::reversedPrefix) [4386,4443,4560,4675,4920,4922,4926,4928]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3812 : FrontierCandidates.empty deadline 7 15 (3812::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3812::reversedPrefix) [4221,4268,4444,4561,4676,4884,4921,4923,4927,4929]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3816 : FrontierCandidates.empty deadline 7 15 (3816::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3816::reversedPrefix) [4225,4448,4565,4680,4888,4925,4927,4931,4933]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3819 : FrontierCandidates.empty deadline 7 15 (3819::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3819::reversedPrefix) [4228,4275,4451,4683,4891,4928,4930,4934,4936]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3820 : FrontierCandidates.empty deadline 7 15 (3820::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3820::reversedPrefix) [4229,4276,4395,4452,4569,4684,4892,4929,4931,4935,4937]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3821 : FrontierCandidates.empty deadline 7 15 (3821::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3821::reversedPrefix) [4230,4396,4453,4570,4685,4893,4930,4932,4936,4938]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3823 : FrontierCandidates.empty deadline 7 15 (3823::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3823::reversedPrefix) [4232,4455,4687,4895,4932,4934,4938,4940]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3824 : FrontierCandidates.empty deadline 7 15 (3824::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3824::reversedPrefix) [4233,4280,4456,4573,4688,4896,4933,4935,4939,4941]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3826 : FrontierCandidates.empty deadline 7 15 (3826::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3826::reversedPrefix) [4235,4282,4401,4458,4575,4898,4935,4937,4941,4943]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3830 : FrontierCandidates.empty deadline 7 15 (3830::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3830::reversedPrefix) [4239,4286,4405,4462,4579,4902,4939,4941,4945,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3833 : FrontierCandidates.empty deadline 7 15 (3833::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3833::reversedPrefix) [4242,4289,4408,4465,4582,4905,4942,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3836 : FrontierCandidates.empty deadline 7 15 (3836::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3836::reversedPrefix) [4245,4292,4411,4468,4585,4700,4908,4945,4947]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3841 : FrontierCandidates.empty deadline 7 15 (3841::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3841::reversedPrefix) [4250,4297,4416,4473,4590,4705,4913]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3842 : FrontierCandidates.empty deadline 7 15 (3842::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3842::reversedPrefix) [4251,4298,4417,4474,4591,4706,4914]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3847 : FrontierCandidates.empty deadline 7 15 (3847::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3847::reversedPrefix) [4256,4422,4479,4596,4711,4919]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3848 : FrontierCandidates.empty deadline 7 15 (3848::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3848::reversedPrefix) [4257,4423,4480,4597,4712,4920]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3850 : FrontierCandidates.empty deadline 7 15 (3850::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3850::reversedPrefix) [4259,4306,4482,4599,4714,4922]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3851 : FrontierCandidates.empty deadline 7 15 (3851::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3851::reversedPrefix) [4260,4307,4426,4483,4600,4715,4923]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3855 : FrontierCandidates.empty deadline 7 15 (3855::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3855::reversedPrefix) [4264,4311,4430,4487,4719,4927]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3867 : FrontierCandidates.empty deadline 7 15 (3867::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3867::reversedPrefix) [4276,4323,4442,4499,4616,4731,4939]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3872 : FrontierCandidates.empty deadline 7 15 (3872::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3872::reversedPrefix) [4281,4328,4447,4504,4621,4736,4944]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3876 : FrontierCandidates.empty deadline 7 15 (3876::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3876::reversedPrefix) [4285,4332,4451,4508,4625,4740]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3878 : FrontierCandidates.empty deadline 7 15 (3878::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3878::reversedPrefix) [4287,4334,4453,4510,4627,4742]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3884 : FrontierCandidates.empty deadline 7 15 (3884::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3884::reversedPrefix) [4293,4340,4459,4516,4633,4748]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3888 : FrontierCandidates.empty deadline 7 15 (3888::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3888::reversedPrefix) [4297,4344,4463,4520,4637,4752]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3917 : FrontierCandidates.empty deadline 7 15 (3917::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3917::reversedPrefix) [4326,4373,4492,4549,4666,4781]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3919 : FrontierCandidates.empty deadline 7 15 (3919::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3919::reversedPrefix) [4328,4375,4494,4551,4783]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3920 : FrontierCandidates.empty deadline 7 15 (3920::reversedPrefix)=true := by
  apply FrontierCandidates.children_empty deadline 6 15 (3920::reversedPrefix) [4329,4376,4495,4552,4669,4784]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys23 : List Nat := [3811,3812,3816,3819,3820,3821,3823,3824,3826,3830,3833,3836,3841,3842,3847,3848,3850,3851,3854,3855,3858,3867,3872,3873,3876,3877,3878,3880,3881,3884,3885,3888,3892,3894,3895,3898,3902,3904,3905,3906,3907,3909,3911,3913,3914,3915,3916,3917,3918,3919,3920,3921,3922,3923,3924]

theorem holds23 : keys23.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys23,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3811
  next => exact part_3812
  next => exact part_3816
  next => exact part_3819
  next => exact part_3820
  next => exact part_3821
  next => exact part_3823
  next => exact part_3824
  next => exact part_3826
  next => exact part_3830
  next => exact part_3833
  next => exact part_3836
  next => exact part_3841
  next => exact part_3842
  next => exact part_3847
  next => exact part_3848
  next => exact part_3850
  next => exact part_3851
  next => decide +kernel
  next => exact part_3855
  next => decide +kernel
  next => exact part_3867
  next => exact part_3872
  next => decide +kernel
  next => exact part_3876
  next => decide +kernel
  next => exact part_3878
  next => decide +kernel
  next => decide +kernel
  next => exact part_3884
  next => decide +kernel
  next => exact part_3888
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => exact part_3917
  next => decide +kernel
  next => exact part_3919
  next => exact part_3920
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds23
