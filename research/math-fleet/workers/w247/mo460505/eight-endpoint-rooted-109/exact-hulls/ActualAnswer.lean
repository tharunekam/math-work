prelude
import CubeAnswer
import ActualSection0
import ActualSection1
import ActualSection2
import ActualSection3
import ActualSection4
import ActualSection5
import ActualSection6
import ActualSection7
set_option Elab.async false
namespace W247.Cube

def GeneratedInTable (a b c x : Nat) : Prop :=
  ∀ (P : Nat → Prop), ClosedInTable P → P a → P b → P c → P x

theorem allActualSectionsClosed (a b c : Bool) : ClosedInTable (fun x => x ∈ cubePlane a b c) := by
  cases a <;> cases b <;> cases c
  · exact closedActualSection0
  · exact closedActualSection1
  · exact closedActualSection2
  · exact closedActualSection3
  · exact closedActualSection4
  · exact closedActualSection5
  · exact closedActualSection6
  · exact closedActualSection7

theorem eightExactHulls (a b c : Bool) (x : Nat) :
    GeneratedInTable (endpoint 1 a) (endpoint 2 b) (endpoint 3 c) x ↔ x ∈ cubePlane a b c := by
  constructor
  · intro h
    apply h (fun t => t ∈ cubePlane a b c) (allActualSectionsClosed a b c)
    all_goals cases a <;> cases b <;> cases c <;> decide +kernel
  · intro hx P closed ha hb hc
    cases a <;> cases b <;> cases c
    · exact generateActual0 closed ha hb hc x hx
    · exact generateActual1 closed ha hb hc x hx
    · exact generateActual2 closed ha hb hc x hx
    · exact generateActual3 closed ha hb hc x hx
    · exact generateActual4 closed ha hb hc x hx
    · exact generateActual5 closed ha hb hc x hx
    · exact generateActual6 closed ha hb hc x hx
    · exact generateActual7 closed ha hb hc x hx

#print axioms allActualSectionsClosed
#print axioms eightExactHulls
end W247.Cube
