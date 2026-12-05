module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3141 : FrontierSearch.empty block deadline 6 15 (3141::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3141::reversedPrefix) [3716,3773,4213,4250,4252,4256,4258,4383,4453,4473,4487,4492,4496,4501,4504,4509,4518,4548,4551,4557,4561,4566,4575,4597,4600,4639,4648,4687,4721]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3146 : FrontierSearch.empty block deadline 6 15 (3146::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3146::reversedPrefix) [3721,3778,3895,4255,4261,4284,4311,4325,4328,4347,4388,4458,4478,4483,4492,4497,4501,4506,4514,4515,4523,4551,4553,4556,4562,4566,4580,4594,4605,4639,4653,4703,4718]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3148 : FrontierSearch.empty block deadline 6 15 (3148::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3148::reversedPrefix) [3604,3658,4257,4259,4327,4330,4349,4460,4480,4485,4494,4499,4503,4508,4511,4516,4517,4525,4553,4555,4564,4573,4596,4601,4640,4641,4655,4720,4723,4728]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3164 : FrontierSearch.empty block deadline 6 15 (3164::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3164::reversedPrefix) [3573,3796,3913,4236,4273,4275,4281,4317,4329,4343,4406,4476,4496,4501,4510,4515,4519,4527,4533,4541,4569,4574,4580,4584,4598,4612,4617,4620,4623,4657,4710]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3167 : FrontierSearch.empty block deadline 6 15 (3167::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3167::reversedPrefix) [3623,3916,4239,4276,4278,4282,4284,4332,4349,4368,4409,4479,4504,4513,4518,4527,4535,4536,4544,4583,4587,4592,4601,4623,4626,4665,4674,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3179 : FrontierSearch.empty block deadline 6 15 (3179::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3179::reversedPrefix) [3635,3689,3754,4043,4251,4288,4290,4294,4317,4332,4358,4361,4380,4491,4511,4539,4542,4547,4548,4556,4584,4595,4599,4604,4613,4627,4632,4635,4638,4677,4686,4725]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3191 : FrontierSearch.empty block deadline 6 15 (3191::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3191::reversedPrefix) [3647,3701,3823,3940,4300,4306,4329,4344,4356,4370,4373,4392,4433,4503,4523,4528,4537,4551,4559,4560,4596,4598,4601,4625,4639,4647,4650,4683,4684]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3193 : FrontierSearch.empty block deadline 6 15 (3193::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3193::reversedPrefix) [3703,3768,3942,4057,4310,4331,4375,4435,4505,4525,4539,4548,4556,4562,4570,4598,4600,4609,4613,4618,4627,4641,4649,4652,4685,4686,4691]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3195_3705 : FrontierSearch.empty block deadline 5 16 (3705::3195::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3705::3195::reversedPrefix) [4777,4822,5017,5042,5074,5164,5203,5262,5318,5323,5376,5399,5401,5402,5410,5431,5436,5449,5527,5549,5550,5552,5573,5574,5579,5654,5669,5674]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3195 : FrontierSearch.empty block deadline 6 15 (3195::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3195::reversedPrefix) [3604,3705,3944,4306,4310,4312,4333,4348,4374,4396,4437,4507,4527,4541,4558,4563,4564,4600,4602,4605,4620,4629,4643,4648,4651,4654,4687,4688]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    next => decide +kernel
    next => exact part_3195_3705
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel
    next => decide +kernel

private theorem part_3196 : FrontierSearch.empty block deadline 6 15 (3196::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3196::reversedPrefix) [4060,4268,4307,4311,4313,4334,4349,4361,4375,4438,4508,4528,4533,4542,4547,4551,4556,4565,4573,4601,4606,4612,4621,4630,4644,4649,4655,4688,4689]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3203 : FrontierSearch.empty block deadline 6 15 (3203::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3203::reversedPrefix) [3612,3778,3952,4067,4275,4314,4318,4356,4368,4382,4385,4404,4445,4515,4535,4549,4554,4558,4580,4608,4610,4613,4619,4628,4637,4651,4662,4695,4701,4710]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3205 : FrontierSearch.empty block deadline 6 15 (3205::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3205::reversedPrefix) [3715,3954,4314,4322,4343,4358,4384,4447,4517,4537,4542,4551,4556,4560,4565,4573,4574,4610,4612,4625,4630,4639,4653,4658,4661,4664,4703,4712]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3209 : FrontierSearch.empty block deadline 6 15 (3209::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3209::reversedPrefix) [3719,3784,3841,3958,4281,4318,4326,4347,4362,4374,4388,4410,4451,4521,4541,4555,4560,4564,4569,4586,4616,4619,4625,4657,4662,4665,4702,4707,4716]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3222 : FrontierSearch.empty block deadline 6 15 (3222::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3222::reversedPrefix) [3732,3797,3971,4086,4294,4331,4337,4339,4375,4401,4423,4464,4554,4559,4573,4585,4590,4591,4599,4629,4638,4642,4647,4670,4675,4681,4714,4715,4720,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3234 : FrontierSearch.empty block deadline 6 15 (3234::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3234::reversedPrefix) [3809,3983,4306,4349,4351,4413,4416,4435,4476,4566,4585,4594,4597,4639,4641,4644,4650,4654,4682,4687,4726,4727,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3240 : FrontierSearch.empty block deadline 6 15 (3240::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3240::reversedPrefix) [3696,3750,3872,3989,4104,4312,4349,4351,4357,4378,4393,4405,4419,4422,4441,4482,4552,4586,4591,4595,4600,4603,4608,4609,4617,4650,4665,4674,4688,4699,4732,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3246 : FrontierSearch.empty block deadline 6 15 (3246::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3246::reversedPrefix) [3702,3821,3878,3995,4110,4318,4355,4357,4361,4363,4411,4447,4558,4578,4583,4592,4597,4601,4606,4609,4623,4651,4662,4666,4699,4702,4705]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys1 : List Nat := [3141,3146,3148,3164,3167,3179,3191,3193,3195,3196,3203,3205,3209,3222,3234,3240,3246]

theorem holds1 : keys1.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys1,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3141
  next => exact part_3146
  next => exact part_3148
  next => exact part_3164
  next => exact part_3167
  next => exact part_3179
  next => exact part_3191
  next => exact part_3193
  next => exact part_3195
  next => exact part_3196
  next => exact part_3203
  next => exact part_3205
  next => exact part_3209
  next => exact part_3222
  next => exact part_3234
  next => exact part_3240
  next => exact part_3246

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds1
