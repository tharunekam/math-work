module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_2898 : FrontierSearch.empty block deadline 6 15 (2898::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (2898::reversedPrefix) [3647,3762,3970,4015,4080,4099,4140,4210,4235,4249,4266,4314,4332,4351,4354,4357,4405,4444,4455,4470,4478,4480,4513,4516,4523,4528,4535,4541,4554,4559,4569,4593,4594,4595,4596,4601,4603,4609,4629,4631,4639,4641,4642,4645,4653,4662,4675,4678,4679,4682,4713,4718,4720,4721,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_2898
