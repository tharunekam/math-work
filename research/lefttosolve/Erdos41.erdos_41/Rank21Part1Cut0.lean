module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3141 : FrontierSearch.empty block deadline 6 15 (3141::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3141::reversedPrefix) [3716,3773,4213,4250,4252,4256,4258,4383,4453,4473,4487,4492,4496,4501,4504,4509,4518,4548,4551,4557,4561,4566,4575,4597,4600,4639,4648,4687,4721]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3146 : FrontierSearch.empty block deadline 6 15 (3146::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3146::reversedPrefix) [3721,3778,3895,4255,4261,4284,4311,4325,4328,4347,4388,4458,4478,4483,4492,4497,4501,4506,4514,4515,4523,4551,4553,4556,4562,4566,4580,4594,4605,4639,4653,4703,4718]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3148 : FrontierSearch.empty block deadline 6 15 (3148::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3148::reversedPrefix) [3604,3658,4257,4259,4327,4330,4349,4460,4480,4485,4494,4499,4503,4508,4511,4516,4517,4525,4553,4555,4564,4573,4596,4601,4640,4641,4655,4720,4723,4728]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3164 : FrontierSearch.empty block deadline 6 15 (3164::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3164::reversedPrefix) [3573,3796,3913,4236,4273,4275,4281,4317,4329,4343,4406,4476,4496,4501,4510,4515,4519,4527,4533,4541,4569,4574,4580,4584,4598,4612,4617,4620,4623,4657,4710]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3164
