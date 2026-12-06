prelude
import EndpointAllocation

namespace MO515077.EndpointAllocation.Order5

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

-- Exact integral shortlex vertex labels in index order, p=t, m=t⁻¹.
-- ppppp mmmmm pppps mmmms pppsm mmmsp ppsmm mmspp ppsms mmsps
-- psmmm msppp psmms mspps psmsp mspsm spppp smmmm sppps smmms
-- sppsm smmsp spsmm smspp spsms smsps
def arcs : List Arc := [
  ⟨0,0,819,13⟩,
  ⟨1,1,819,13⟩,
  ⟨0,2,499,333⟩,
  ⟨1,3,499,333⟩,
  ⟨2,4,691,141⟩,
  ⟨3,5,691,141⟩,
  ⟨4,6,755,77⟩,
  ⟨5,7,755,77⟩,
  ⟨4,8,435,397⟩,
  ⟨5,9,435,397⟩,
  ⟨6,10,755,77⟩,
  ⟨7,11,755,77⟩,
  ⟨6,12,499,333⟩,
  ⟨7,13,499,333⟩,
  ⟨8,14,627,205⟩,
  ⟨9,15,627,205⟩,
  ⟨10,17,819,13⟩,
  ⟨11,16,819,13⟩,
  ⟨10,19,307,525⟩,
  ⟨11,18,307,525⟩,
  ⟨12,21,819,13⟩,
  ⟨13,20,819,13⟩,
  ⟨14,23,819,13⟩,
  ⟨15,22,819,13⟩,
  ⟨14,25,307,525⟩,
  ⟨15,24,307,525⟩,
  ⟨16,0,819,13⟩,
  ⟨17,1,819,13⟩,
  ⟨16,2,512,320⟩,
  ⟨17,3,512,320⟩,
  ⟨18,4,819,13⟩,
  ⟨19,5,819,13⟩,
  ⟨20,6,819,13⟩,
  ⟨21,7,819,13⟩,
  ⟨20,8,512,320⟩,
  ⟨21,9,512,320⟩,
  ⟨22,10,691,141⟩,
  ⟨23,11,691,141⟩,
  ⟨22,12,640,192⟩,
  ⟨23,13,640,192⟩,
  ⟨24,14,819,13⟩,
  ⟨25,15,819,13⟩]

private theorem checked : valid 26 832 arcs=true := by decide
private theorem balanced : ∀ i : Fin 26, load arcs i.val=1344 := by decide

theorem sharp (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ arcs → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    13*tally selected arcs ≤ 21*mass p 26 := by
  have bound := density 26 832 1344 arcs checked balanced p selected h
  omega

#print axioms sharp
end MO515077.EndpointAllocation.Order5
