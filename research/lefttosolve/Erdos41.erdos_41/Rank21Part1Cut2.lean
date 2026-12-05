module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3195_3705 : FrontierSearch.empty block deadline 5 16 (3705::3195::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 4 16 (3705::3195::reversedPrefix) [4777,4822,5017,5042,5074,5164,5203,5262,5318,5323,5376,5399,5401,5402,5410,5431,5436,5449,5527,5549,5550,5552,5573,5574,5579,5654,5669,5674]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3195 : FrontierSearch.empty block deadline 6 15 (3195::reversedPrefix)=true := by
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

theorem part_3196 : FrontierSearch.empty block deadline 6 15 (3196::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3196::reversedPrefix) [4060,4268,4307,4311,4313,4334,4349,4361,4375,4438,4508,4528,4533,4542,4547,4551,4556,4565,4573,4601,4606,4612,4621,4630,4644,4649,4655,4688,4689]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3203 : FrontierSearch.empty block deadline 6 15 (3203::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3203::reversedPrefix) [3612,3778,3952,4067,4275,4314,4318,4356,4368,4382,4385,4404,4445,4515,4535,4549,4554,4558,4580,4608,4610,4613,4619,4628,4637,4651,4662,4695,4701,4710]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3205 : FrontierSearch.empty block deadline 6 15 (3205::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3205::reversedPrefix) [3715,3954,4314,4322,4343,4358,4384,4447,4517,4537,4542,4551,4556,4560,4565,4573,4574,4610,4612,4625,4630,4639,4653,4658,4661,4664,4703,4712]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3209 : FrontierSearch.empty block deadline 6 15 (3209::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3209::reversedPrefix) [3719,3784,3841,3958,4281,4318,4326,4347,4362,4374,4388,4410,4451,4521,4541,4555,4560,4564,4569,4586,4616,4619,4625,4657,4662,4665,4702,4707,4716]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3209
