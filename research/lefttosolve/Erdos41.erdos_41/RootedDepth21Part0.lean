module
prelude
public import Rank21Cut2704
public import Rank21Cut2898
public import Rank21Cut2926
public import Rank21Cut2971
public import Rank21CutRemainder0

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

def keys0 : List Nat := [2704,2898,2926,2971,3000,3022,3058,3112,3123]

theorem holds0 : keys0.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys0,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_2704
  next => exact part_2898
  next => exact part_2926
  next => exact part_2971
  next => exact part_3000
  next => exact part_3022
  next => exact part_3058
  next => exact part_3112
  next => exact part_3123

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds0
