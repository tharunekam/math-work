module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3000 : FrontierSearch.empty block deadline 6 15 (3000::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3000::reversedPrefix) [3456,4072,4111,4115,4117,4153,4182,4201,4332,4337,4363,4368,4369,4405,4410,4416,4420,4453,4492,4493,4498,4507,4557,4575,4580,4582,4598,4613,4618,4625,4627,4629,4630,4637,4639,4643,4661,4670,4674,4695,4705]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3022 : FrontierSearch.empty block deadline 6 15 (3022::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3022::reversedPrefix) [3478,3654,4094,4175,4187,4223,4264,4334,4359,4368,4373,4382,4432,4438,4442,4470,4514,4520,4579,4597,4602,4620,4623,4635,4637,4640,4649,4651,4678,4683,4692,4717,4718,4719,4720]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3058 : FrontierSearch.empty block deadline 6 15 (3058::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3058::reversedPrefix) [3633,3922,4167,4169,4173,4175,4196,4211,4223,4237,4259,4300,4370,4395,4404,4409,4413,4418,4435,4463,4465,4474,4478,4483,4492,4506,4511,4514,4517,4556,4565,4630,4673,4683,4685,4687,4688,4695,4701,4714,4728,4729,4732]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3112 : FrontierSearch.empty block deadline 6 15 (3112::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3112::reversedPrefix) [3976,4221,4223,4227,4229,4250,4294,4354,4444,4463,4467,4472,4475,4480,4481,4517,4519,4522,4528,4537,4604,4605,4610,4619,4669,4713,4725,4727,4730]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3123_3633 : FrontierSearch.empty block deadline 5 16 (3633::3123::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3633::3123::reversedPrefix) [4748,4750,5002,5038,5058,5131,5246,5258,5289,5330,5336,5429,5470,5507,5512,5519,5523,5525,5527,5531,5546,5548,5558,5568,5597,5625,5629,5638,5640,5652]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3123 : FrontierSearch.empty block deadline 6 15 (3123::reversedPrefix)=true := by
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

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3123
