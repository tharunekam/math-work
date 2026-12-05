module
prelude
public import Rank21Part1Cut0
public import Rank21Part1Cut1
public import Rank21Part1Cut2
public import Rank21Part1Cut3

@[expose] public section

namespace Erdos41.RootedDepth21Lower

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

def keys1 : List Nat := [3141,3146,3148,3164,3167,3179,3191,3193,3195,3196,3203,3205,3209,3222,3234,3240,3246]

theorem holds1 : keys1.all childDies=true := by
  apply List.all_eq_true.mpr
  intro x hx
  simp only [keys1,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_3141
  next => exact part_3146
  next => exact part_3148
  next => exact part_3164
  next => exact part_3167
  next => exact part_3179
  next => exact part_3191
  next => exact part_3193
  next => exact part_3195
  next => exact part_3196
  next => exact part_3203
  next => exact part_3205
  next => exact part_3209
  next => exact part_3222
  next => exact part_3234
  next => exact part_3240
  next => exact part_3246

end Erdos41.RootedDepth21Lower
#print axioms Erdos41.RootedDepth21Lower.holds1
