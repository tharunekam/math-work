module
prelude
public import Rank21Part4Cut0
public import Rank21Part4Cut1
public import Rank21Part4Cut2

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

def keys4 : List Nat := [3501,3503,3509,3513,3515,3519,3522,3527,3529,3530,3533,3535,3540,3543,3546,3547,3558,3561,3564,3573,3581,3582,3584,3585,3586,3598,3603,3604,3607,3609,3611,3612,3615,3616,3617,3619,3621,3623,3625,3633,3635,3637,3638,3642,3644,3645,3646,3647,3650,3654,3655,3657,3658,3662,3664,3666,3667,3668,3669,3671]

theorem holds4 : keys4.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => decide +kernel
  next => exact part_3503
  next => exact part_3509
  next => exact part_3513
  next => exact part_3515
  next => decide +kernel
  next => exact part_3522
  next => exact part_3527
  next => exact part_3529
  next => exact part_3530
  next => exact part_3533
  next => exact part_3535
  next => exact part_3540
  next => exact part_3543
  next => exact part_3546
  next => exact part_3547
  next => exact part_3558
  next => exact part_3561
  next => decide +kernel
  next => exact part_3573
  next => decide +kernel
  next => exact part_3582
  next => decide +kernel
  next => decide +kernel
  next => exact part_3586
  next => exact part_3598
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => exact part_3615
  next => decide +kernel
  next => exact part_3617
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
  next => exact part_3655
  next => exact part_3657
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds4
