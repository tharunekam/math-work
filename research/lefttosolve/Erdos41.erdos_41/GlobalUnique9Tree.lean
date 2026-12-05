module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import GlobalUnique9Cut1
public import GlobalUnique9Cut2
public import GlobalUnique9Cut3

@[expose] public section
namespace Erdos41.GlobalUnique9Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem next_0 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 7 1 [0] 2=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 7 1 [0] [1,3] 2 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  next => exact off_0_1
  next => exact off_0_3

theorem certificate : FrontierUniquePath.Check 278 (fun i => 278*i^3/729) 1 [0] [2,8,21,45,54,122,194,278] :=
  ⟨next_0,next_0_2,next_0_2_8,next_0_2_8_21,next_0_2_8_21_45,next_0_2_8_21_45_54,next_0_2_8_21_45_54_122,next_0_2_8_21_45_54_122_194,trivial⟩

end Erdos41.GlobalUnique9Certificate
#print axioms Erdos41.GlobalUnique9Certificate.certificate
