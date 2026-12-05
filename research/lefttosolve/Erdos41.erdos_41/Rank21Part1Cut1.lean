module
prelude
public import RootedDepth21Base

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

theorem part_3167 : FrontierSearch.empty block deadline 6 15 (3167::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3167::reversedPrefix) [3623,3916,4239,4276,4278,4282,4284,4332,4349,4368,4409,4479,4504,4513,4518,4527,4535,4536,4544,4583,4587,4592,4601,4623,4626,4665,4674,4724]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3179 : FrontierSearch.empty block deadline 6 15 (3179::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3179::reversedPrefix) [3635,3689,3754,4043,4251,4288,4290,4294,4317,4332,4358,4361,4380,4491,4511,4539,4542,4547,4548,4556,4584,4595,4599,4604,4613,4627,4632,4635,4638,4677,4686,4725]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3191 : FrontierSearch.empty block deadline 6 15 (3191::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3191::reversedPrefix) [3647,3701,3823,3940,4300,4306,4329,4344,4356,4370,4373,4392,4433,4503,4523,4528,4537,4551,4559,4560,4596,4598,4601,4625,4639,4647,4650,4683,4684]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem part_3193 : FrontierSearch.empty block deadline 6 15 (3193::reversedPrefix)=true := by
  apply FrontierSplitting.children_empty block deadline 5 15 (3193::reversedPrefix) [3703,3768,3942,4057,4310,4331,4375,4435,4505,4525,4539,4548,4556,4562,4570,4598,4600,4609,4613,4618,4627,4641,4649,4652,4685,4686,4691]
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.part_3193
