prelude
import EndpointAllocation

namespace MO515077.EndpointAllocation.Order4

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

-- Exact integral shortlex vertex labels in index order, p=t, m=t⁻¹.
-- pppp mmmm ppps mmms ppsm mmsp psmm mspp psms msps
-- sppp smmm spps smms spsm smsp
def arcs : List Arc := [
  ⟨0,0,504,8⟩,
  ⟨1,1,504,8⟩,
  ⟨0,2,312,200⟩,
  ⟨1,3,312,200⟩,
  ⟨2,4,440,72⟩,
  ⟨3,5,440,72⟩,
  ⟨4,6,440,72⟩,
  ⟨5,7,440,72⟩,
  ⟨4,8,312,200⟩,
  ⟨5,9,312,200⟩,
  ⟨6,11,504,8⟩,
  ⟨7,10,504,8⟩,
  ⟨6,13,184,328⟩,
  ⟨7,12,184,328⟩,
  ⟨8,15,504,8⟩,
  ⟨9,14,504,8⟩,
  ⟨10,0,504,8⟩,
  ⟨11,1,504,8⟩,
  ⟨10,2,320,192⟩,
  ⟨11,3,320,192⟩,
  ⟨12,4,504,8⟩,
  ⟨13,5,504,8⟩,
  ⟨14,6,440,72⟩,
  ⟨15,7,440,72⟩,
  ⟨14,8,384,128⟩,
  ⟨15,9,384,128⟩]

private theorem checked : valid 16 512 arcs=true := by decide
private theorem balanced : ∀ i : Fin 16, load arcs i.val=832 := by decide

theorem sharp (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ arcs → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    8*tally selected arcs ≤ 13*mass p 16 := by
  have bound := density 16 512 832 arcs checked balanced p selected h
  omega

#print axioms sharp
end MO515077.EndpointAllocation.Order4
