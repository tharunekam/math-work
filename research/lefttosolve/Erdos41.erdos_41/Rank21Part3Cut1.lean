module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3429 : FrontierSearch.empty block deadline 6 15 (3429::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3429::reversedPrefix) [3885,3939,4004,4061,4178,4293,4501,4538,4540,4544,4567,4582,4594,4608,4630]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3433 : FrontierSearch.empty block deadline 6 15 (3433::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3433::reversedPrefix) [3842,3943,4065,4182,4505,4542,4544,4548,4550,4586,4598,4612,4675]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3434 : FrontierSearch.empty block deadline 6 15 (3434::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3434::reversedPrefix) [4066,4183,4298,4506,4543,4545,4549,4587,4599,4613,4635,4676]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3436 : FrontierSearch.empty block deadline 6 15 (3436::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3436::reversedPrefix) [3892,3946,4011,4068,4185,4508,4545,4547,4551,4553,4574,4601,4618,4637,4678]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3440 : FrontierSearch.empty block deadline 6 15 (3440::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3440::reversedPrefix) [3950,4015,4072,4189,4512,4551,4555,4557,4578,4593,4605,4619,4641,4682]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3445 : FrontierSearch.empty block deadline 6 15 (3445::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3445::reversedPrefix) [3854,3955,4020,4194,4309,4517,4554,4560,4562,4583,4598,4610,4627,4687]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3447 : FrontierSearch.empty block deadline 6 15 (3447::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3447::reversedPrefix) [3957,4022,4079,4196,4311,4519,4556,4558,4562,4564,4612,4626,4629,4648,4689]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3448 : FrontierSearch.empty block deadline 6 15 (3448::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3448::reversedPrefix) [3904,3958,4023,4080,4197,4312,4520,4557,4559,4563,4586,4601,4613,4627,4649]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3452 : FrontierSearch.empty block deadline 6 15 (3452::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3452::reversedPrefix) [3962,4027,4201,4316,4524,4561,4563,4567,4590,4605,4617,4653]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3452
