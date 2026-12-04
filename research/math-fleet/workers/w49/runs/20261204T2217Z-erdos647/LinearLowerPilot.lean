module

public import LinearWheelTile

@[expose] public section
namespace W49.LinearWheelTile
open W49.LowerWheelCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lower_linear_8192 : Excludes 19486683 19494875 :=
  W49.LinearWheelTile.excludes_block 19486683 8192 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r113, r137, r181, r709, r727, r929] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lower_linear_65536 : Excludes 19486683 19552219 :=
  W49.LinearWheelTile.excludes_block 19486683 65536 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r97, r101, r103, r107, r113, r137, r139, r151, r157, r163, r173, r181, r197, r199, r223, r263, r281, r313, r349, r367, r709, r727, r929, r1013] (by decide +kernel)

#print axioms lower_linear_8192
#print axioms lower_linear_65536
end W49.LinearWheelTile
