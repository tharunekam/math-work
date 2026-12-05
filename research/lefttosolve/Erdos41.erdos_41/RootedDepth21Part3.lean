module
prelude
public import Rank21Part3Cut0
public import Rank21Part3Cut1
public import Rank21Part3Cut2
public import Rank21Part3Cut3

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

def keys3 : List Nat := [3389,3403,3410,3411,3412,3413,3417,3419,3420,3429,3433,3434,3436,3440,3443,3445,3447,3448,3452,3455,3456,3457,3458,3462,3463,3464,3478,3479,3481,3484,3485,3489,3491,3500]

theorem holds3 : keys3.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3389
  next => exact part_3403
  next => exact part_3410
  next => exact part_3411
  next => exact part_3412
  next => exact part_3413
  next => exact part_3417
  next => decide +kernel
  next => exact part_3420
  next => exact part_3429
  next => exact part_3433
  next => exact part_3434
  next => exact part_3436
  next => exact part_3440
  next => decide +kernel
  next => exact part_3445
  next => exact part_3447
  next => exact part_3448
  next => exact part_3452
  next => exact part_3455
  next => exact part_3456
  next => exact part_3457
  next => exact part_3458
  next => exact part_3462
  next => exact part_3463
  next => exact part_3464
  next => exact part_3478
  next => exact part_3479
  next => decide +kernel
  next => exact part_3484
  next => exact part_3485
  next => exact part_3489
  next => exact part_3491
  next => exact part_3500

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds3
