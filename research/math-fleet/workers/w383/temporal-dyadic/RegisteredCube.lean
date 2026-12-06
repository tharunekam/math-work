import W383Registered
import CubeDegree

/-! An unsigned cube-boundary degree estimate implies the registered center-density discrepancy bound. -/

namespace Rule30Cube

private theorem sign_equals (b : Bool) : Rule30DyadicAnd.sign b =
    if b then (1:Int) else -1 := by cases b <;> rfl

theorem registered_H2_of_degree_control (control : DegreeControl Rule30.centerColumn) :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 := by
  intro q hq
  obtain ⟨n₀,h⟩:=small_of_degree_control Rule30.centerColumn control q (by omega)
  refine ⟨n₀,?_⟩
  intro n hn
  simpa [part,sign_equals] using h n hn

end Rule30Cube
#print axioms Rule30Cube.registered_H2_of_degree_control
