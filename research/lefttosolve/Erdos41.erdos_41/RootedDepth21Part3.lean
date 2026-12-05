module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

private theorem part_3389 : FrontierSearch.empty block deadline 6 15 (3389::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3389::reversedPrefix) [3798,3964,4021,4253,4498,4504,4506,4527,4542,4554,4590,4631,4701,4721,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3403 : FrontierSearch.empty block deadline 6 15 (3403::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3403::reversedPrefix) [3812,3913,3978,4514,4518,4520,4541,4556,4582,4604,4645,4715]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3410 : FrontierSearch.empty block deadline 6 15 (3410::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3410::reversedPrefix) [3819,3920,3985,4042,4274,4482,4519,4521,4525,4527,4548,4563,4575,4592,4652,4722]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3411 : FrontierSearch.empty block deadline 6 15 (3411::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3411::reversedPrefix) [3820,3867,3921,3986,4043,4483,4520,4526,4564,4576,4590,4593,4612,4653,4723]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3412 : FrontierSearch.empty block deadline 6 15 (3412::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3412::reversedPrefix) [3821,3922,4161,4276,4484,4523,4529,4550,4565,4591,4594,4613,4654,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3413 : FrontierSearch.empty block deadline 6 15 (3413::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3413::reversedPrefix) [3923,3988,4045,4162,4485,4524,4528,4530,4551,4566,4578,4592,4595,4655,4725]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3417 : FrontierSearch.empty block deadline 6 15 (3417::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3417::reversedPrefix) [3826,3873,3927,3992,4049,4166,4281,4526,4528,4555,4570,4596,4599,4618,4729]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3420 : FrontierSearch.empty block deadline 6 15 (3420::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3420::reversedPrefix) [3876,3995,4169,4492,4529,4535,4558,4573,4585,4599,4602,4621]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3429 : FrontierSearch.empty block deadline 6 15 (3429::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3429::reversedPrefix) [3885,3939,4004,4061,4178,4293,4501,4538,4540,4544,4567,4582,4594,4608,4630]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3433 : FrontierSearch.empty block deadline 6 15 (3433::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3433::reversedPrefix) [3842,3943,4065,4182,4505,4542,4544,4548,4550,4586,4598,4612,4675]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3434 : FrontierSearch.empty block deadline 6 15 (3434::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3434::reversedPrefix) [4066,4183,4298,4506,4543,4545,4549,4587,4599,4613,4635,4676]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3436 : FrontierSearch.empty block deadline 6 15 (3436::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3436::reversedPrefix) [3892,3946,4011,4068,4185,4508,4545,4547,4551,4553,4574,4601,4618,4637,4678]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3440 : FrontierSearch.empty block deadline 6 15 (3440::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3440::reversedPrefix) [3950,4015,4072,4189,4512,4551,4555,4557,4578,4593,4605,4619,4641,4682]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3445 : FrontierSearch.empty block deadline 6 15 (3445::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3445::reversedPrefix) [3854,3955,4020,4194,4309,4517,4554,4560,4562,4583,4598,4610,4627,4687]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3447 : FrontierSearch.empty block deadline 6 15 (3447::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3447::reversedPrefix) [3957,4022,4079,4196,4311,4519,4556,4558,4562,4564,4612,4626,4629,4648,4689]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3448 : FrontierSearch.empty block deadline 6 15 (3448::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3448::reversedPrefix) [3904,3958,4023,4080,4197,4312,4520,4557,4559,4563,4586,4601,4613,4627,4649]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3452 : FrontierSearch.empty block deadline 6 15 (3452::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3452::reversedPrefix) [3962,4027,4201,4316,4524,4561,4563,4567,4590,4605,4617,4653]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3455 : FrontierSearch.empty block deadline 6 15 (3455::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3455::reversedPrefix) [3911,3965,4204,4319,4527,4564,4566,4570,4608,4620]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3456 : FrontierSearch.empty block deadline 6 15 (3456::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3456::reversedPrefix) [3966,4031,4088,4205,4528,4565,4567,4573,4594,4621,4635,4638,4657]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3457 : FrontierSearch.empty block deadline 6 15 (3457::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3457::reversedPrefix) [3913,3967,4206,4529,4566,4574,4595,4639,4658,4699]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3458 : FrontierSearch.empty block deadline 6 15 (3458::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3458::reversedPrefix) [3914,3968,4090,4207,4530,4567,4569,4573,4575,4596,4623,4637,4640,4700]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3462 : FrontierSearch.empty block deadline 6 15 (3462::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3462::reversedPrefix) [3972,4037,4094,4211,4326,4573,4579,4600,4641,4644,4663,4704]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3463 : FrontierSearch.empty block deadline 6 15 (3463::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3463::reversedPrefix) [3872,3919,4038,4095,4212,4327,4535,4574,4578,4580,4601,4616,4628,4642,4645,4664]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3464 : FrontierSearch.empty block deadline 6 15 (3464::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3464::reversedPrefix) [3873,3920,3974,4213,4328,4536,4573,4575,4579,4581,4602,4617,4629,4643,4665,4706]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3478 : FrontierSearch.empty block deadline 6 15 (3478::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3478::reversedPrefix) [3934,3988,4053,4110,4227,4550,4587,4595,4616,4631,4643,4657,4679,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3479 : FrontierSearch.empty block deadline 6 15 (3479::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3479::reversedPrefix) [3888,3935,3989,4054,4111,4228,4343,4551,4588,4590,4594,4596,4617,4632,4644,4721]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3484 : FrontierSearch.empty block deadline 6 15 (3484::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3484::reversedPrefix) [3940,4059,4116,4233,4348,4556,4593,4595,4599,4601,4649,4663,4666,4685,4726]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3485 : FrontierSearch.empty block deadline 6 15 (3485::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3485::reversedPrefix) [3894,3941,3995,4060,4117,4234,4349,4557,4594,4596,4600,4602,4623,4638,4650,4664,4686,4727]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3489 : FrontierSearch.empty block deadline 6 15 (3489::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3489::reversedPrefix) [3898,3945,3999,4064,4238,4561,4598,4600,4604,4606,4627,4642,4654,4731]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3491 : FrontierSearch.empty block deadline 6 15 (3491::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3491::reversedPrefix) [3947,4001,4066,4240,4355,4563,4600,4602,4606,4608,4629,4644,4670,4692,4733]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem part_3500 : FrontierSearch.empty block deadline 6 15 (3500::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3500::reversedPrefix) [3909,3956,4132,4249,4364,4609,4617,4638,4653,4679,4682,4701]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def keys3 : List Nat := [3389,3403,3410,3411,3412,3413,3417,3419,3420,3429,3433,3434,3436,3440,3443,3445,3447,3448,3452,3455,3456,3457,3458,3462,3463,3464,3478,3479,3481,3484,3485,3489,3491,3500]

theorem holds3 : keys3.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3389
  next => exact part_3403
  next => exact part_3410
  next => exact part_3411
  next => exact part_3412
  next => exact part_3413
  next => exact part_3417
  next => decide +kernel
  next => exact part_3420
  next => exact part_3429
  next => exact part_3433
  next => exact part_3434
  next => exact part_3436
  next => exact part_3440
  next => decide +kernel
  next => exact part_3445
  next => exact part_3447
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
  next => decide +kernel
  next => exact part_3484
  next => exact part_3485
  next => exact part_3489
  next => exact part_3491
  next => exact part_3500

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds3
