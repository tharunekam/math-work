module
prelude
public import RootedDepth22Base

@[expose] public section

namespace Erdos41.RootedDepth22Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

def keys25 : List Nat := [4047,4048,4049,4050,4053,4054,4057,4058,4059,4060,4061,4062,4064,4065,4066,4067,4068,4070,4071,4072,4074]

theorem holds25 : keys25.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys25,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end Erdos41.RootedDepth22Lower
#print axioms Erdos41.RootedDepth22Lower.holds25
