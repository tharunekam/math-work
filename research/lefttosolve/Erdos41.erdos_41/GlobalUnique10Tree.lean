module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import GlobalUnique10Cut1
public import GlobalUnique10Cut2
public import GlobalUnique10Cut3

@[expose] public section
namespace Erdos41.GlobalUnique10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem next_0 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 8 1 [0] 2=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 8 1 [0] [1,3] 2 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  next => exact off_0_1
  next => exact off_0_3

theorem certificate : FrontierUniquePath.Check 419 (fun i => 215*i^3/512) 1 [0] [2,5,14,34,47,143,215,303,406] :=
  ⟨next_0,next_0_2,next_0_2_5,next_0_2_5_14,next_0_2_5_14_34,next_0_2_5_14_34_47,next_0_2_5_14_34_47_143,next_0_2_5_14_34_47_143_215,next_0_2_5_14_34_47_143_215_303,trivial⟩

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.certificate
