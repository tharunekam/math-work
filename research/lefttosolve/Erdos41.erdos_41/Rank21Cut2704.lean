module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_2704 : FrontierSearch.empty block deadline 6 15 (2704::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2704::reversedPrefix) [3776,3819,3905,3946,4041,4050,4064,4067,4072,4081,4120,4124,4157,4196,4202,4261,4286,4331,4333,4341,4347,4374,4409,4412,4415,4430,4437,4445,4447,4448,4451,4457,4459,4468,4474,4481,4488,4496,4502,4510,4519,4524,4530,4541,4548,4550,4553,4555,4558,4567,4578,4581,4583,4586,4590,4598,4603,4612,4629,4630,4632,4641,4667,4678,4681,4685,4699,4702,4712,4720,4724,4734]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_2704
