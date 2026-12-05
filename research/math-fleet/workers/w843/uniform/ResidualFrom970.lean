import UniformTransfer
import QuadraticResidual

/-! Transfer to the exact quadratic residual recorded in the canonical R5.H2.R1 source. -/

namespace Fleet687.Uniform

theorem registered_residual_of_970 (bound : type_of% @Erdos970.erdos_970) :
    Fleet687.Quadratic.H1 :=
  Fleet687.Quadratic.residual_of_little_o (part_ii_of_970 bound)

#print axioms registered_residual_of_970

end Fleet687.Uniform
