import SixPhysical
import SixPackedPilot4
import PatternRestriction

namespace Erdos132.SixPacking.Pilot4
open Erdos132.ReflectedPattern (Certificate)
open Erdos132.PatternRestriction (Realizable)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem denied {n : Nat} [NeZero n] (s : Certificate) (ok : caseChecked n 6 s=true)
    (hits : ∀ c : Fin 6, ∃ i j : Fin n, i<j ∧ Physical.label s.word i j=c) :
    ¬Realizable (Physical.label (n:=n) (k:=6) s.word) := by
  rintro ⟨p,x,hp,hx,edges⟩
  exact Physical.excludes_realization s ok p hp x hx edges hits

theorem forbidden_case5_0 : ¬Realizable (Physical.label (n:=5) (k:=6) case5_0.word) :=
  denied case5_0 case5_0_ok (by decide +kernel)
#print axioms forbidden_case5_0

theorem forbidden_case5_4 : ¬Realizable (Physical.label (n:=5) (k:=6) case5_4.word) :=
  denied case5_4 case5_4_ok (by decide +kernel)
#print axioms forbidden_case5_4

theorem forbidden_case6_9 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_9.word) :=
  denied case6_9 case6_9_ok (by decide +kernel)
#print axioms forbidden_case6_9

end Erdos132.SixPacking.Pilot4
#print axioms Erdos132.SixPacking.Pilot4.denied
