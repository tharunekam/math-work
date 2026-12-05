import FleetHelpers.RegistrationOrder10Pairs
import FleetHelpers.RegistrationOrder10Block0
import FleetHelpers.RegistrationOrder10Block1
import FleetHelpers.RegistrationOrder10Block2
import FleetHelpers.RegistrationOrder10Block3
import FleetHelpers.RegistrationOrder10Block4
import FleetHelpers.RegistrationOrder10Block5
import FleetHelpers.RegistrationOrder10Block6
import FleetHelpers.RegistrationOrder10Block7
import FleetHelpers.RegistrationOrder10Block8
import FleetHelpers.RegistrationOrder10Block9
import FleetHelpers.RegistrationOrder10Block10
import FleetHelpers.RegistrationOrder10Block11
import FleetHelpers.RegistrationOrder10Block12
import FleetHelpers.RegistrationOrder10Block13
import FleetHelpers.RegistrationOrder10Block14
import FleetHelpers.RegistrationOrder10Block15
import FleetHelpers.RegistrationOrder10Block16
import FleetHelpers.RegistrationOrder10Block17
import FleetHelpers.RegistrationOrder10Block18

namespace FleetHelpers.RegistrationBasis.Order10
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

theorem certificate : Basis 10 := by
  refine ⟨pair_basis.1, pair_basis.2, ?_⟩
  exact (all_cons t0 (all_cons t1 (all_cons t2 (all_cons t3 (all_cons t4 (all_cons t5 (all_cons t6 (all_cons t7 (all_cons t8 (all_cons t9 (all_cons t10 (all_cons t11 (all_cons t12 (all_cons t13 (all_cons t14 (all_cons t15 (all_cons t16 (all_cons t17 (all_cons t18 (all_cons t19 (all_cons t20 (all_cons t21 (all_cons t22 (all_cons t23 (all_cons t24 (all_cons t25 (all_cons t26 (all_cons t27 (all_cons t28 (all_cons t29 (all_cons t30 (all_cons t31 (all_cons t32 (all_cons t33 (all_cons t34 (all_cons t35 (all_cons t36 (all_cons t37 (all_cons t38 (all_cons t39 (all_cons t40 (all_cons t41 (all_cons t42 (all_cons t43 (all_cons t44 (all_cons t45 (all_cons t46 (all_cons t47 (all_cons t48 (all_cons t49 (all_cons t50 (all_cons t51 (all_cons t52 (all_cons t53 (all_cons t54 (all_cons t55 (all_cons t56 (all_cons t57 (all_cons t58 (all_cons t59 (all_cons t60 (all_cons t61 (all_cons t62 (all_cons t63 (all_cons t64 (all_cons t65 (all_cons t66 (all_cons t67 (all_cons t68 (all_cons t69 (all_cons t70 (all_cons t71 (all_cons t72 (all_cons t73 (all_cons t74 (all_cons t75 (all_cons t76 (all_cons t77 (all_cons t78 (all_cons t79 (all_cons t80 (all_cons t81 (all_cons t82 (all_cons t83 (all_cons t84 (all_cons t85 (all_cons t86 (all_cons t87 (all_cons t88 (all_cons t89 (all_cons t90 (all_cons t91 (all_cons t92 (all_cons t93 (all_cons t94 (all_cons t95 (all_cons t96 (all_cons t97 (all_cons t98 (all_cons t99 (all_cons t100 (all_cons t101 (all_cons t102 (all_cons t103 (all_cons t104 (all_cons t105 (all_cons t106 (all_cons t107 (all_cons t108 (all_cons t109 (all_cons t110 (all_cons t111 (all_cons t112 (all_cons t113 (all_cons t114 (all_cons t115 (all_cons t116 (all_cons t117 (all_cons t118 (all_cons t119 all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms certificate
end FleetHelpers.RegistrationBasis.Order10
