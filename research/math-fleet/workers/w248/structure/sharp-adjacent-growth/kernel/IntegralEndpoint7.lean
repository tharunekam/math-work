prelude
import EndpointAllocation

namespace MO515077.EndpointAllocation.Order7

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

-- Exact integral shortlex vertex labels in index order, p=t, m=t⁻¹.
-- ppppppp mmmmmmm pppppps mmmmmms pppppsm mmmmmsp ppppsmm mmmmspp ppppsms mmmmsps
-- pppsmmm mmmsppp pppsmms mmmspps pppsmsp mmmspsm ppsmmmm mmspppp ppsmmms mmsppps
-- ppsmmsp mmsppsm ppsmspp mmspsmm ppsmsps mmspsms psmmmmm msppppp psmmmms mspppps
-- psmmmsp mspppsm psmmspp msppsmm psmmsps msppsms psmsppp mspsmmm psmspps mspsmms
-- psmspsm mspsmsp spppppp smmmmmm sppppps smmmmms sppppsm smmmmsp spppsmm smmmspp
-- spppsms smmmsps sppsmmm smmsppp sppsmms smmspps sppsmsp smmspsm spsmmmm smspppp
-- spsmmms smsppps spsmmsp smsppsm spsmspp smspsmm spsmsps smspsms
def arcs : List Arc := [
  ⟨0,0,2142,34⟩,
  ⟨1,1,2142,34⟩,
  ⟨0,2,1310,866⟩,
  ⟨1,3,1310,866⟩,
  ⟨2,4,1822,354⟩,
  ⟨3,5,1822,354⟩,
  ⟨4,6,1886,290⟩,
  ⟨5,7,1886,290⟩,
  ⟨4,8,1246,930⟩,
  ⟨5,9,1246,930⟩,
  ⟨6,10,1886,290⟩,
  ⟨7,11,1886,290⟩,
  ⟨6,12,1310,866⟩,
  ⟨7,13,1310,866⟩,
  ⟨8,14,1758,418⟩,
  ⟨9,15,1758,418⟩,
  ⟨10,16,1950,226⟩,
  ⟨11,17,1950,226⟩,
  ⟨10,18,1118,1058⟩,
  ⟨11,19,1118,1058⟩,
  ⟨12,20,1950,226⟩,
  ⟨13,21,1950,226⟩,
  ⟨14,22,1950,226⟩,
  ⟨15,23,1950,226⟩,
  ⟨14,24,1118,1058⟩,
  ⟨15,25,1118,1058⟩,
  ⟨16,26,1950,226⟩,
  ⟨17,27,1950,226⟩,
  ⟨16,28,1310,866⟩,
  ⟨17,29,1310,866⟩,
  ⟨18,30,1630,546⟩,
  ⟨19,31,1630,546⟩,
  ⟨20,32,1950,226⟩,
  ⟨21,33,1950,226⟩,
  ⟨20,34,1310,866⟩,
  ⟨21,35,1310,866⟩,
  ⟨22,36,1950,226⟩,
  ⟨23,37,1950,226⟩,
  ⟨22,38,1310,866⟩,
  ⟨23,39,1310,866⟩,
  ⟨24,40,1630,546⟩,
  ⟨25,41,1630,546⟩,
  ⟨26,43,2142,34⟩,
  ⟨27,42,2142,34⟩,
  ⟨26,45,798,1378⟩,
  ⟨27,44,798,1378⟩,
  ⟨28,47,2142,34⟩,
  ⟨29,46,2142,34⟩,
  ⟨30,49,2142,34⟩,
  ⟨31,48,2142,34⟩,
  ⟨30,51,798,1378⟩,
  ⟨31,50,798,1378⟩,
  ⟨32,53,2142,34⟩,
  ⟨33,52,2142,34⟩,
  ⟨32,55,798,1378⟩,
  ⟨33,54,798,1378⟩,
  ⟨34,57,2142,34⟩,
  ⟨35,56,2142,34⟩,
  ⟨36,59,2142,34⟩,
  ⟨37,58,2142,34⟩,
  ⟨36,61,798,1378⟩,
  ⟨37,60,798,1378⟩,
  ⟨38,63,2142,34⟩,
  ⟨39,62,2142,34⟩,
  ⟨40,65,2142,34⟩,
  ⟨41,64,2142,34⟩,
  ⟨40,67,798,1378⟩,
  ⟨41,66,798,1378⟩,
  ⟨42,0,2142,34⟩,
  ⟨43,1,2142,34⟩,
  ⟨42,2,1344,832⟩,
  ⟨43,3,1344,832⟩,
  ⟨44,4,2142,34⟩,
  ⟨45,5,2142,34⟩,
  ⟨46,6,2142,34⟩,
  ⟨47,7,2142,34⟩,
  ⟨46,8,1344,832⟩,
  ⟨47,9,1344,832⟩,
  ⟨48,10,2014,162⟩,
  ⟨49,11,2014,162⟩,
  ⟨48,12,1472,704⟩,
  ⟨49,13,1472,704⟩,
  ⟨50,14,2142,34⟩,
  ⟨51,15,2142,34⟩,
  ⟨52,16,2142,34⟩,
  ⟨53,17,2142,34⟩,
  ⟨52,18,1344,832⟩,
  ⟨53,19,1344,832⟩,
  ⟨54,20,2142,34⟩,
  ⟨55,21,2142,34⟩,
  ⟨56,22,2142,34⟩,
  ⟨57,23,2142,34⟩,
  ⟨56,24,1344,832⟩,
  ⟨57,25,1344,832⟩,
  ⟨58,26,1822,354⟩,
  ⟨59,27,1822,354⟩,
  ⟨58,28,1664,512⟩,
  ⟨59,29,1664,512⟩,
  ⟨60,30,2142,34⟩,
  ⟨61,31,2142,34⟩,
  ⟨62,32,1822,354⟩,
  ⟨63,33,1822,354⟩,
  ⟨62,34,1664,512⟩,
  ⟨63,35,1664,512⟩,
  ⟨64,36,1822,354⟩,
  ⟨65,37,1822,354⟩,
  ⟨64,38,1664,512⟩,
  ⟨65,39,1664,512⟩,
  ⟨66,40,2142,34⟩,
  ⟨67,41,2142,34⟩]

private theorem checked : valid 68 2176 arcs=true := by decide
private theorem balanced : ∀ i : Fin 68, load arcs i.val=3520 := by decide

theorem sharp (p : Nat → Nat) (selected : Arc → Nat)
    (h : ∀ e, e ∈ arcs → selected e ≤ p e.source ∧ selected e ≤ p e.target) :
    34*tally selected arcs ≤ 55*mass p 68 := by
  have bound := density 68 2176 3520 arcs checked balanced p selected h
  omega

#print axioms sharp
end MO515077.EndpointAllocation.Order7
