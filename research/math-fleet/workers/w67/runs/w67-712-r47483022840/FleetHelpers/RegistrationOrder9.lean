import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order9
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem all_nil {α : Type*} {p : α → Prop} : ∀ a ∈ ([] : List α), p a := by simp
private theorem all_cons {α : Type*} {p : α → Prop} {a : α} {l : List α}
    (head : p a) (tail : ∀ b ∈ l, p b) : ∀ b ∈ a::l, p b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact head
  · exact tail b hb

private theorem t0 : Local 9 [0,1,2] := by decide +kernel
private theorem t1 : Local 9 [0,1,3] := by decide +kernel
private theorem t2 : Local 9 [0,1,4] := by decide +kernel
private theorem t3 : Local 9 [0,1,5] := by decide +kernel
private theorem t4 : Local 9 [0,1,6] := by decide +kernel
private theorem t5 : Local 9 [0,1,7] := by decide +kernel
private theorem t6 : Local 9 [0,1,8] := by decide +kernel
private theorem t7 : Local 9 [0,2,3] := by decide +kernel
private theorem t8 : Local 9 [0,2,4] := by decide +kernel
private theorem t9 : Local 9 [0,2,5] := by decide +kernel
private theorem t10 : Local 9 [0,2,6] := by decide +kernel
private theorem t11 : Local 9 [0,2,7] := by decide +kernel
private theorem t12 : Local 9 [0,2,8] := by decide +kernel
private theorem t13 : Local 9 [0,3,4] := by decide +kernel
private theorem t14 : Local 9 [0,3,5] := by decide +kernel
private theorem t15 : Local 9 [0,3,6] := by decide +kernel
private theorem t16 : Local 9 [0,3,7] := by decide +kernel
private theorem t17 : Local 9 [0,3,8] := by decide +kernel
private theorem t18 : Local 9 [0,4,5] := by decide +kernel
private theorem t19 : Local 9 [0,4,6] := by decide +kernel
private theorem t20 : Local 9 [0,4,7] := by decide +kernel
private theorem t21 : Local 9 [0,4,8] := by decide +kernel
private theorem t22 : Local 9 [0,5,6] := by decide +kernel
private theorem t23 : Local 9 [0,5,7] := by decide +kernel
private theorem t24 : Local 9 [0,5,8] := by decide +kernel
private theorem t25 : Local 9 [0,6,7] := by decide +kernel
private theorem t26 : Local 9 [0,6,8] := by decide +kernel
private theorem t27 : Local 9 [0,7,8] := by decide +kernel
private theorem t28 : Local 9 [1,2,3] := by decide +kernel
private theorem t29 : Local 9 [1,2,4] := by decide +kernel
private theorem t30 : Local 9 [1,2,5] := by decide +kernel
private theorem t31 : Local 9 [1,2,6] := by decide +kernel
private theorem t32 : Local 9 [1,2,7] := by decide +kernel
private theorem t33 : Local 9 [1,2,8] := by decide +kernel
private theorem t34 : Local 9 [1,3,4] := by decide +kernel
private theorem t35 : Local 9 [1,3,5] := by decide +kernel
private theorem t36 : Local 9 [1,3,6] := by decide +kernel
private theorem t37 : Local 9 [1,3,7] := by decide +kernel
private theorem t38 : Local 9 [1,3,8] := by decide +kernel
private theorem t39 : Local 9 [1,4,5] := by decide +kernel
private theorem t40 : Local 9 [1,4,6] := by decide +kernel
private theorem t41 : Local 9 [1,4,7] := by decide +kernel
private theorem t42 : Local 9 [1,4,8] := by decide +kernel
private theorem t43 : Local 9 [1,5,6] := by decide +kernel
private theorem t44 : Local 9 [1,5,7] := by decide +kernel
private theorem t45 : Local 9 [1,5,8] := by decide +kernel
private theorem t46 : Local 9 [1,6,7] := by decide +kernel
private theorem t47 : Local 9 [1,6,8] := by decide +kernel
private theorem t48 : Local 9 [1,7,8] := by decide +kernel
private theorem t49 : Local 9 [2,3,4] := by decide +kernel
private theorem t50 : Local 9 [2,3,5] := by decide +kernel
private theorem t51 : Local 9 [2,3,6] := by decide +kernel
private theorem t52 : Local 9 [2,3,7] := by decide +kernel
private theorem t53 : Local 9 [2,3,8] := by decide +kernel
private theorem t54 : Local 9 [2,4,5] := by decide +kernel
private theorem t55 : Local 9 [2,4,6] := by decide +kernel
private theorem t56 : Local 9 [2,4,7] := by decide +kernel
private theorem t57 : Local 9 [2,4,8] := by decide +kernel
private theorem t58 : Local 9 [2,5,6] := by decide +kernel
private theorem t59 : Local 9 [2,5,7] := by decide +kernel
private theorem t60 : Local 9 [2,5,8] := by decide +kernel
private theorem t61 : Local 9 [2,6,7] := by decide +kernel
private theorem t62 : Local 9 [2,6,8] := by decide +kernel
private theorem t63 : Local 9 [2,7,8] := by decide +kernel
private theorem t64 : Local 9 [3,4,5] := by decide +kernel
private theorem t65 : Local 9 [3,4,6] := by decide +kernel
private theorem t66 : Local 9 [3,4,7] := by decide +kernel
private theorem t67 : Local 9 [3,4,8] := by decide +kernel
private theorem t68 : Local 9 [3,5,6] := by decide +kernel
private theorem t69 : Local 9 [3,5,7] := by decide +kernel
private theorem t70 : Local 9 [3,5,8] := by decide +kernel
private theorem t71 : Local 9 [3,6,7] := by decide +kernel
private theorem t72 : Local 9 [3,6,8] := by decide +kernel
private theorem t73 : Local 9 [3,7,8] := by decide +kernel
private theorem t74 : Local 9 [4,5,6] := by decide +kernel
private theorem t75 : Local 9 [4,5,7] := by decide +kernel
private theorem t76 : Local 9 [4,5,8] := by decide +kernel
private theorem t77 : Local 9 [4,6,7] := by decide +kernel
private theorem t78 : Local 9 [4,6,8] := by decide +kernel
private theorem t79 : Local 9 [4,7,8] := by decide +kernel
private theorem t80 : Local 9 [5,6,7] := by decide +kernel
private theorem t81 : Local 9 [5,6,8] := by decide +kernel
private theorem t82 : Local 9 [5,7,8] := by decide +kernel
private theorem t83 : Local 9 [6,7,8] := by decide +kernel

theorem certificate : Basis 9 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (all_cons t0 (all_cons t1 (all_cons t2 (all_cons t3 (all_cons t4 (all_cons t5 (all_cons t6 (all_cons t7 (all_cons t8 (all_cons t9 (all_cons t10 (all_cons t11 (all_cons t12 (all_cons t13 (all_cons t14 (all_cons t15 (all_cons t16 (all_cons t17 (all_cons t18 (all_cons t19 (all_cons t20 (all_cons t21 (all_cons t22 (all_cons t23 (all_cons t24 (all_cons t25 (all_cons t26 (all_cons t27 (all_cons t28 (all_cons t29 (all_cons t30 (all_cons t31 (all_cons t32 (all_cons t33 (all_cons t34 (all_cons t35 (all_cons t36 (all_cons t37 (all_cons t38 (all_cons t39 (all_cons t40 (all_cons t41 (all_cons t42 (all_cons t43 (all_cons t44 (all_cons t45 (all_cons t46 (all_cons t47 (all_cons t48 (all_cons t49 (all_cons t50 (all_cons t51 (all_cons t52 (all_cons t53 (all_cons t54 (all_cons t55 (all_cons t56 (all_cons t57 (all_cons t58 (all_cons t59 (all_cons t60 (all_cons t61 (all_cons t62 (all_cons t63 (all_cons t64 (all_cons t65 (all_cons t66 (all_cons t67 (all_cons t68 (all_cons t69 (all_cons t70 (all_cons t71 (all_cons t72 (all_cons t73 (all_cons t74 (all_cons t75 (all_cons t76 (all_cons t77 (all_cons t78 (all_cons t79 (all_cons t80 (all_cons t81 (all_cons t82 (all_cons t83 all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms certificate
end FleetHelpers.RegistrationBasis.Order9
