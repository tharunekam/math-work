prelude
import EndpointAllocation

namespace MO515077.EndpointAllocation.Order2

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

-- Exact integral shortlex vertex labels in index order, p=t, m=t⁻¹.
-- pp mm ps ms sp sm
def arcs : List Arc := [
  ⟨0,0,189,3⟩,
  ⟨1,1,189,3⟩,
  ⟨0,2,125,67⟩,
  ⟨1,3,125,67⟩,
  ⟨2,5,189,3⟩,
  ⟨3,4,189,3⟩,
  ⟨4,0,189,3⟩,
  ⟨5,1,189,3⟩,
  ⟨4,2,128,64⟩,
  ⟨5,3,128,64⟩]

private theorem checked : valid 6 192 arcs=true := by decide
private theorem balanced : ∀ i : Fin 6, load arcs i.val=320 := by decide

theorem sharp (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ arcs → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    3*tally selected arcs ≤ 5*mass p 6 := by
  have bound := density 6 192 320 arcs checked balanced p selected h
  omega

#print axioms sharp
end MO515077.EndpointAllocation.Order2
