module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3260 : FrontierSearch.empty block deadline 6 15 (3260::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3260::reversedPrefix) [3669,3716,3892,4124,4332,4369,4371,4375,4413,4439,4442,4461,4502,4592,4597,4606,4620,4623,4628,4629,4637,4665,4667,4670,4676,4713,4719]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3261 : FrontierSearch.empty block deadline 6 15 (3261::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3261::reversedPrefix) [3717,3836,4333,4370,4376,4378,4426,4440,4443,4462,4503,4573,4593,4598,4607,4612,4616,4621,4624,4629,4630,4638,4677,4681,4686,4695,4709,4714,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3264 : FrontierSearch.empty block deadline 6 15 (3264::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3264::reversedPrefix) [4336,4373,4375,4379,4381,4443,4465,4506,4576,4596,4601,4610,4619,4624,4627,4632,4633,4641,4669,4674,4680,4684,4712,4717,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3271 : FrontierSearch.empty block deadline 6 15 (3271::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3271::reversedPrefix) [4020,4343,4380,4382,4386,4388,4409,4436,4450,4453,4472,4603,4608,4617,4626,4639,4640,4648,4678,4681,4687,4691,4705,4719,4724,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3274 : FrontierSearch.empty block deadline 6 15 (3274::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3274::reversedPrefix) [3683,3730,3784,3906,4023,4383,4385,4389,4412,4439,4453,4456,4475,4516,4586,4620,4625,4629,4642,4643,4651,4679,4681,4684,4699,4722,4727,4730,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3277 : FrontierSearch.empty block deadline 6 15 (3277::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3277::reversedPrefix) [3686,3733,3909,4141,4349,4386,4388,4392,4415,4430,4456,4459,4478,4609,4628,4632,4637,4640,4645,4654,4682,4684,4687,4702,4725,4730,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3289 : FrontierSearch.empty block deadline 6 15 (3289::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3289::reversedPrefix) [3698,3799,3921,4038,4153,4361,4404,4406,4442,4454,4468,4471,4490,4531,4601,4621,4626,4635,4640,4644,4649,4652,4658,4666,4699,4705,4709,4714,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3292 : FrontierSearch.empty block deadline 6 15 (3292::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3292::reversedPrefix) [3701,3748,3802,3867,3924,4041,4364,4401,4407,4409,4430,4445,4457,4471,4474,4493,4604,4624,4638,4643,4647,4652,4655,4661,4669,4699,4702,4712,4717,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3313 : FrontierSearch.empty block deadline 6 15 (3313::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3313::reversedPrefix) [3722,3769,3823,3888,3945,4062,4385,4422,4430,4451,4466,4478,4492,4495,4555,4625,4645,4664,4673,4676,4681,4682,4718,4720,4723,4729,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3327 : FrontierSearch.empty block deadline 6 15 (3327::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3327::reversedPrefix) [3902,3959,4191,4436,4438,4442,4444,4465,4480,4492,4506,4509,4528,4569,4639,4664,4673,4682,4687,4704,4732,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3330 : FrontierSearch.empty block deadline 6 15 (3330::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3330::reversedPrefix) [3905,3962,4079,4194,4441,4445,4447,4468,4483,4495,4509,4512,4531,4642,4662,4667,4676,4681,4685,4699,4707]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3335 : FrontierSearch.empty block deadline 6 15 (3335::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3335::reversedPrefix) [3791,3967,4199,4407,4444,4450,4452,4473,4488,4500,4514,4517,4536,4647,4667,4681,4686,4695,4703,4704]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3343 : FrontierSearch.empty block deadline 6 15 (3343::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3343::reversedPrefix) [3752,3799,3918,4207,4415,4452,4454,4458,4460,4481,4496,4522,4525,4544,4585,4655,4675,4680,4689,4706,4711,4712,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3346 : FrontierSearch.empty block deadline 6 15 (3346::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3346::reversedPrefix) [3755,3802,3921,3978,4095,4210,4418,4455,4457,4461,4463,4484,4499,4511,4525,4528,4547,4588,4658,4683,4692,4701,4714,4715,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3347 : FrontierSearch.empty block deadline 6 15 (3347::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3347::reversedPrefix) [3922,3979,4211,4419,4456,4458,4462,4464,4500,4512,4526,4529,4548,4679,4702,4707,4710,4715,4716,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3350 : FrontierSearch.empty block deadline 6 15 (3350::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3350::reversedPrefix) [3982,4099,4214,4459,4461,4465,4467,4488,4503,4515,4529,4551,4662,4682,4701,4705,4710,4713,4718,4719,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3364 : FrontierSearch.empty block deadline 6 15 (3364::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3364::reversedPrefix) [3773,3820,3939,4228,4436,4473,4475,4479,4481,4502,4517,4529,4543,4565,4606,4676,4710,4719,4727,4732,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3376 : FrontierSearch.empty block deadline 6 15 (3376::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3376::reversedPrefix) [3785,4240,4485,4487,4491,4493,4514,4529,4541,4555,4558,4618,4688,4708,4713,4722,4727,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3381 : FrontierSearch.empty block deadline 6 15 (3381::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3381::reversedPrefix) [3790,3956,4245,4490,4492,4498,4519,4560,4563,4623,4713,4718,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3385 : FrontierSearch.empty block deadline 6 15 (3385::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3385::reversedPrefix) [3841,3895,3960,4017,4249,4457,4494,4496,4500,4502,4523,4538,4550,4564,4567,4586,4627,4717,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3386 : FrontierSearch.empty block deadline 6 15 (3386::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3386::reversedPrefix) [3795,3842,3961,4250,4458,4495,4497,4501,4503,4524,4539,4565,4587,4628,4718,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3388 : FrontierSearch.empty block deadline 6 15 (3388::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3388::reversedPrefix) [3797,3898,3963,4020,4252,4460,4497,4499,4505,4526,4541,4553,4570,4630,4700,4720,4725,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys2 : List Nat := [3260,3261,3264,3271,3274,3277,3289,3292,3313,3327,3330,3335,3343,3346,3347,3350,3364,3376,3381,3385,3386,3388]

theorem holds2 : keys2.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3260
  next => exact part_3261
  next => exact part_3264
  next => exact part_3271
  next => exact part_3274
  next => exact part_3277
  next => exact part_3289
  next => exact part_3292
  next => exact part_3313
  next => exact part_3327
  next => exact part_3330
  next => exact part_3335
  next => exact part_3343
  next => exact part_3346
  next => exact part_3347
  next => exact part_3350
  next => exact part_3364
  next => exact part_3376
  next => exact part_3381
  next => exact part_3385
  next => exact part_3386
  next => exact part_3388

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds2
