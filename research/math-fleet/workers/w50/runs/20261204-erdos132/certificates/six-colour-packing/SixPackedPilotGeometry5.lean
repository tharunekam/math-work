import SixPhysical
import SixPackedPilot5
import PatternRestriction

namespace Erdos132.SixPacking.Pilot5
open Erdos132.ReflectedPattern (Certificate)
open Erdos132.PatternRestriction (Realizable)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem denied {n : Nat} [NeZero n] (s : Certificate) (ok : caseChecked n 6 s=true)
    (hits : ∀ c : Fin 6, ∃ i j : Fin n, i<j ∧ Physical.label s.word i j=c) :
    ¬Realizable (Physical.label (n:=n) (k:=6) s.word) := by
  rintro ⟨p,x,hp,hx,edges⟩
  exact Physical.excludes_realization s ok p hp x hx edges hits

theorem forbidden_case6_firstQuintic : ¬Realizable (Physical.label (n:=6) (k:=6) case6_firstQuintic.word) :=
  denied case6_firstQuintic case6_firstQuintic_ok (by decide +kernel)
#print axioms forbidden_case6_firstQuintic

end Erdos132.SixPacking.Pilot5
#print axioms Erdos132.SixPacking.Pilot5.denied
