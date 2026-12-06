prelude
import EndpointAllocation

namespace MO515077.EndpointAllocation.Order6

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

-- Exact integral shortlex vertex labels in index order, p=t, m=t⁻¹.
-- pppppp mmmmmm ppppps mmmmms ppppsm mmmmsp pppsmm mmmspp pppsms mmmsps
-- ppsmmm mmsppp ppsmms mmspps ppsmsp mmspsm psmmmm mspppp psmmms msppps
-- psmmsp msppsm psmspp mspsmm psmsps mspsms sppppp smmmmm spppps smmmms
-- spppsm smmmsp sppsmm smmspp sppsms smmsps spsmmm smsppp spsmms smspps
-- spsmsp smspsm
def arcs : List Arc := [
  ⟨0,0,1323,21⟩,
  ⟨1,1,1323,21⟩,
  ⟨0,2,811,533⟩,
  ⟨1,3,811,533⟩,
  ⟨2,4,1131,213⟩,
  ⟨3,5,1131,213⟩,
  ⟨4,6,1131,213⟩,
  ⟨5,7,1131,213⟩,
  ⟨4,8,811,533⟩,
  ⟨5,9,811,533⟩,
  ⟨6,10,1195,149⟩,
  ⟨7,11,1195,149⟩,
  ⟨6,12,683,661⟩,
  ⟨7,13,683,661⟩,
  ⟨8,14,1195,149⟩,
  ⟨9,15,1195,149⟩,
  ⟨10,16,1195,149⟩,
  ⟨11,17,1195,149⟩,
  ⟨10,18,811,533⟩,
  ⟨11,19,811,533⟩,
  ⟨12,20,1003,341⟩,
  ⟨13,21,1003,341⟩,
  ⟨14,22,1195,149⟩,
  ⟨15,23,1195,149⟩,
  ⟨14,24,811,533⟩,
  ⟨15,25,811,533⟩,
  ⟨16,27,1323,21⟩,
  ⟨17,26,1323,21⟩,
  ⟨16,29,491,853⟩,
  ⟨17,28,491,853⟩,
  ⟨18,31,1323,21⟩,
  ⟨19,30,1323,21⟩,
  ⟨20,33,1323,21⟩,
  ⟨21,32,1323,21⟩,
  ⟨20,35,491,853⟩,
  ⟨21,34,491,853⟩,
  ⟨22,37,1323,21⟩,
  ⟨23,36,1323,21⟩,
  ⟨22,39,491,853⟩,
  ⟨23,38,491,853⟩,
  ⟨24,41,1323,21⟩,
  ⟨25,40,1323,21⟩,
  ⟨26,0,1323,21⟩,
  ⟨27,1,1323,21⟩,
  ⟨26,2,832,512⟩,
  ⟨27,3,832,512⟩,
  ⟨28,4,1323,21⟩,
  ⟨29,5,1323,21⟩,
  ⟨30,6,1259,85⟩,
  ⟨31,7,1259,85⟩,
  ⟨30,8,896,448⟩,
  ⟨31,9,896,448⟩,
  ⟨32,10,1323,21⟩,
  ⟨33,11,1323,21⟩,
  ⟨32,12,832,512⟩,
  ⟨33,13,832,512⟩,
  ⟨34,14,1323,21⟩,
  ⟨35,15,1323,21⟩,
  ⟨36,16,1131,213⟩,
  ⟨37,17,1131,213⟩,
  ⟨36,18,1024,320⟩,
  ⟨37,19,1024,320⟩,
  ⟨38,20,1323,21⟩,
  ⟨39,21,1323,21⟩,
  ⟨40,22,1131,213⟩,
  ⟨41,23,1131,213⟩,
  ⟨40,24,1024,320⟩,
  ⟨41,25,1024,320⟩]

private theorem checked : valid 42 1344 arcs=true := by decide
private theorem balanced : ∀ i : Fin 42, load arcs i.val=2176 := by decide

theorem sharp (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ arcs → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    21*tally selected arcs ≤ 34*mass p 42 := by
  have bound := density 42 1344 2176 arcs checked balanced p selected h
  omega

#print axioms sharp
end MO515077.EndpointAllocation.Order6
