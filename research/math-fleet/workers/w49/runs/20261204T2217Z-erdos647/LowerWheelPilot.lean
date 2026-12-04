module

public import LowerWheelRules

@[expose] public section
namespace W49.LowerWheelCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pilot_512 : Excludes 19486683 19487195 :=
  excludes_block 19486683 512 [r17, r19, r23, r29, r31, r37, r41, r47, r59, r61, r67, r181] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pilot_2048 : Excludes 19486683 19488731 :=
  excludes_block 19486683 2048 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r137, r181] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pilot_8192 : Excludes 19486683 19494875 :=
  excludes_block 19486683 8192 [r17, r19, r23, r29, r31, r37, r41, r43, r47, r53, r59, r61, r67, r71, r73, r79, r83, r89, r113, r137, r181, r709, r727, r929] (by decide +kernel)

#print axioms pilot_512
#print axioms pilot_2048
#print axioms pilot_8192
end W49.LowerWheelCover
