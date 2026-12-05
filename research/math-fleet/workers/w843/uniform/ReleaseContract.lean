import UniformTransfer
import ReleaseModel

/-! The exact public release target and the canonical primorial implication. -/

namespace Fleet687.Uniform

theorem release_model_iff :
    OAI.Erdos970.NumberTheoryLean.Targets.JacobsthalQuadratic ↔ UniformQuadratic :=
  Iff.rfl

theorem canonical_part_ii_of_release
    (h : OAI.Erdos970.NumberTheoryLean.Targets.JacobsthalQuadratic) :
    type_of% @Erdos687.erdos_687.parts.ii :=
  little_o_of_uniform h

#print axioms release_model_iff
#print axioms canonical_part_ii_of_release

end Fleet687.Uniform
