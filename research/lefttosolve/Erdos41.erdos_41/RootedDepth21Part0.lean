module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_2704 : FrontierSearch.empty block deadline 6 15 (2704::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2704::reversedPrefix) [3776,3819,3905,3946,4041,4050,4064,4067,4072,4081,4120,4124,4157,4196,4202,4261,4286,4331,4333,4341,4347,4374,4409,4412,4415,4430,4437,4445,4447,4448,4451,4457,4459,4468,4474,4481,4488,4496,4502,4510,4519,4524,4530,4541,4548,4550,4553,4555,4558,4567,4578,4581,4583,4586,4590,4598,4603,4612,4629,4630,4632,4641,4667,4678,4681,4685,4699,4702,4712,4720,4724,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2898 : FrontierSearch.empty block deadline 6 15 (2898::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2898::reversedPrefix) [3647,3762,3970,4015,4080,4099,4140,4210,4235,4249,4266,4314,4332,4351,4354,4357,4405,4444,4455,4470,4478,4480,4513,4516,4523,4528,4535,4541,4554,4559,4569,4593,4594,4595,4596,4601,4603,4609,4629,4631,4639,4641,4642,4645,4653,4662,4675,4678,4679,4682,4713,4718,4720,4721,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2926_3436 : FrontierSearch.empty block deadline 5 16 (3436::2926::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3436::2926::reversedPrefix) [4508,4748,4805,4852,4861,4895,4934,5133,5139,5232,5246,5258,5287,5299,5315,5322,5325,5348,5362,5397,5403,5405,5407,5413,5466,5525,5608,5621,5649,5660,5666,5667]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2926_3501 : FrontierSearch.empty block deadline 5 16 (3501::2926::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3501::2926::reversedPrefix) [4838,4852,4869,4921,5076,5172,5196,5232,5245,5248,5271,5297,5299,5346,5355,5364,5400,5413,5517,5521,5554,5560,5572,5618,5649,5651,5656]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2926 : FrontierSearch.empty block deadline 6 15 (2926::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2926::reversedPrefix) [3335,3436,3501,3675,4037,4041,4043,4064,4079,4105,4127,4168,4238,4258,4294,4295,4333,4336,4351,4385,4418,4419,4483,4501,4506,4508,4527,4539,4544,4565,4569,4587,4594,4597,4606,4621,4623,4624,4629,4631,4649,4651,4652,4657,4667,4669,4670,4673,4687,4695,4703,4710,4718,4722,4724,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_2926_3436
    next => exact part_2926_3501
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_2971_3481 : FrontierSearch.empty block deadline 5 16 (3481::2971::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3481::2971::reversedPrefix) [4553,4598,5063,5099,5184,5258,5318,5325,5344,5348,5350,5367,5377,5389,5452,5458,5476,5497,5499,5532,5573,5581,5603,5609,5611,5612,5615]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_2971 : FrontierSearch.empty block deadline 6 15 (2971::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2971::reversedPrefix) [3481,3546,3603,4043,4082,4088,4124,4136,4150,4172,4213,4317,4322,4326,4334,4340,4348,4381,4396,4463,4478,4517,4528,4551,4553,4569,4584,4586,4596,4598,4601,4610,4632,4651,4669,4674,4714,4715,4726,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_2971_3481
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3000 : FrontierSearch.empty block deadline 6 15 (3000::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3000::reversedPrefix) [3456,4072,4111,4115,4117,4153,4182,4201,4332,4337,4363,4368,4369,4405,4410,4416,4420,4453,4492,4493,4498,4507,4557,4575,4580,4582,4598,4613,4618,4625,4627,4629,4630,4637,4639,4643,4661,4670,4674,4695,4705]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3022 : FrontierSearch.empty block deadline 6 15 (3022::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3022::reversedPrefix) [3478,3654,4094,4175,4187,4223,4264,4334,4359,4368,4373,4382,4432,4438,4442,4470,4514,4520,4579,4597,4602,4620,4623,4635,4637,4640,4649,4651,4678,4683,4692,4717,4718,4719,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3058 : FrontierSearch.empty block deadline 6 15 (3058::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3058::reversedPrefix) [3633,3922,4167,4169,4173,4175,4196,4211,4223,4237,4259,4300,4370,4395,4404,4409,4413,4418,4435,4463,4465,4474,4478,4483,4492,4506,4511,4514,4517,4556,4565,4630,4673,4683,4685,4687,4688,4695,4701,4714,4728,4729,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3112 : FrontierSearch.empty block deadline 6 15 (3112::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3112::reversedPrefix) [3976,4221,4223,4227,4229,4250,4294,4354,4444,4463,4467,4472,4475,4480,4481,4517,4519,4522,4528,4537,4604,4605,4610,4619,4669,4713,4725,4727,4730]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123_3633 : FrontierSearch.empty block deadline 5 16 (3633::3123::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3633::3123::reversedPrefix) [4748,4750,5002,5038,5058,5131,5246,5258,5289,5330,5336,5429,5470,5507,5512,5519,5523,5525,5527,5531,5546,5548,5558,5568,5597,5625,5629,5638,5640,5652]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3123 : FrontierSearch.empty block deadline 6 15 (3123::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3123::reversedPrefix) [3633,3698,3755,3872,4195,4234,4238,4240,4261,4276,4324,4435,4455,4460,4469,4478,4483,4491,4492,4500,4528,4530,4533,4539,4543,4548,4576,4579,4616,4621,4630,4669,4695,4721,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => exact part_3123_3633
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

def keys0 : List Nat := [2704,2898,2926,2971,3000,3022,3058,3112,3123]

theorem holds0 : keys0.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_2704
  next => exact part_2898
  next => exact part_2926
  next => exact part_2971
  next => exact part_3000
  next => exact part_3022
  next => exact part_3058
  next => exact part_3112
  next => exact part_3123

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds0
