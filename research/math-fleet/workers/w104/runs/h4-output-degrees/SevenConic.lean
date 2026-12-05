prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas
import Init.RCases

namespace A401119.SevenConic
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

theorem derivative_eval (x : K) :
    (x+1)^7+x^7 = 1+(x^2+x)+(x^2+x)^3 := by grind

private theorem conic_pair {u v : K} (h : u^2+u*v+v^2=1) :
    1+u+u^3 = 1+v+v^3 := by
  have e : (u+v)*(u^2+u*v+v^2) = (u+v)*1 := congrArg ((u+v)*·) h
  grind

/-- The parameter s determines three distinct centres on one cubic fibre.
Only the relation defining v=(s²+s+1)⁻¹ and the condition s⁴≠s are used. -/
theorem three_centres (s v : K) (hs : s^4 ≠ s) (hv : (s^2+s+1)*v=1) :
    let u := s^2*v
    let w := u+v
    u≠v ∧ u≠w ∧ v≠w ∧ 1+u+u^3=1+v+v^3 ∧ 1+v+v^3=1+w+w^3 := by
  dsimp only
  have nv : v≠0 := by intro he; subst v; grind
  have hu : s^2*v ≠ 0 := by
    intro he
    rcases Field.of_mul_eq_zero he with hz | hz
    · exact hs (by grind)
    · exact nv hz
  have hne : s^2*v ≠ v := by
    intro he
    have hprod : (s^2+1)*v=0 := by grind
    rcases Field.of_mul_eq_zero hprod with hz | hz
    · have hh : (s+1)*(s+1)=0 := by grind
      rcases Field.of_mul_eq_zero hh with hc | hc <;> exact hs (by grind)
    · exact nv hz
  have norm : (s^2*v)^2+(s^2*v)*v+v^2=1 := by
    have sq := congrArg (fun z : K => z^2) hv
    grind
  refine ⟨hne,?_,?_,conic_pair norm,conic_pair ?_⟩
  · intro e; exact nv (by grind)
  · intro e; exact hu (by grind)
  · grind

#print axioms three_centres
end A401119.SevenConic
