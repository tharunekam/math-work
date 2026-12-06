prelude
import EndpointAllocation

namespace MO515077.EndpointAllocation.Order3

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

-- Exact integral shortlex vertex labels in index order, p=t, m=t⁻¹.
-- ppp mmm pps mms psm msp spp smm sps sms
def arcs : List Arc := [
  ⟨0,0,315,5⟩,
  ⟨1,1,315,5⟩,
  ⟨0,2,187,133⟩,
  ⟨1,3,187,133⟩,
  ⟨2,4,251,69⟩,
  ⟨3,5,251,69⟩,
  ⟨4,7,315,5⟩,
  ⟨5,6,315,5⟩,
  ⟨4,9,123,197⟩,
  ⟨5,8,123,197⟩,
  ⟨6,0,315,5⟩,
  ⟨7,1,315,5⟩,
  ⟨6,2,192,128⟩,
  ⟨7,3,192,128⟩,
  ⟨8,4,315,5⟩,
  ⟨9,5,315,5⟩]

private theorem checked : valid 10 320 arcs=true := by decide
private theorem balanced : ∀ i : Fin 10, load arcs i.val=512 := by decide

theorem sharp (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ arcs → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    5*tally selected arcs ≤ 8*mass p 10 := by
  have bound := density 10 320 512 arcs checked balanced p selected h
  omega

#print axioms sharp
end MO515077.EndpointAllocation.Order3
