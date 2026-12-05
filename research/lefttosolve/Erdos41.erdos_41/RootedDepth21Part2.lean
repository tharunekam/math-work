module
prelude
public import Rank21Part2Cut0
public import Rank21Part2Cut1
public import Rank21Part2Cut2
public import Rank21Part2Cut3

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

def keys2 : List Nat := [3260,3261,3264,3271,3274,3277,3289,3292,3313,3327,3330,3335,3343,3346,3347,3350,3364,3376,3381,3385,3386,3388]

theorem holds2 : keys2.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3260
  next => exact part_3261
  next => exact part_3264
  next => exact part_3271
  next => exact part_3274
  next => exact part_3277
  next => exact part_3289
  next => exact part_3292
  next => exact part_3313
  next => exact part_3327
  next => exact part_3330
  next => exact part_3335
  next => exact part_3343
  next => exact part_3346
  next => exact part_3347
  next => exact part_3350
  next => exact part_3364
  next => exact part_3376
  next => exact part_3381
  next => exact part_3385
  next => exact part_3386
  next => exact part_3388

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds2
