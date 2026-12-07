import SixPhysical
import SixPackedPilot3
import PatternRestriction

namespace Erdos132.SixPacking.Pilot3
open Erdos132.ReflectedPattern (Certificate)
open Erdos132.PatternRestriction (Realizable)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem denied {n : Nat} [NeZero n] (s : Certificate) (ok : caseChecked n 6 s=true)
    (hits : ∀ c : Fin 6, ∃ i j : Fin n, i<j ∧ Physical.label s.word i j=c) :
    ¬Realizable (Physical.label (n:=n) (k:=6) s.word) := by
  rintro ⟨p,x,hp,hx,edges⟩
  exact Physical.excludes_realization s ok p hp x hx edges hits

theorem forbidden_case5_1 : ¬Realizable (Physical.label (n:=5) (k:=6) case5_1.word) :=
  denied case5_1 case5_1_ok (by decide +kernel)
#print axioms forbidden_case5_1

theorem forbidden_case5_2 : ¬Realizable (Physical.label (n:=5) (k:=6) case5_2.word) :=
  denied case5_2 case5_2_ok (by decide +kernel)
#print axioms forbidden_case5_2

theorem forbidden_case5_3 : ¬Realizable (Physical.label (n:=5) (k:=6) case5_3.word) :=
  denied case5_3 case5_3_ok (by decide +kernel)
#print axioms forbidden_case5_3

theorem forbidden_case6_0 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_0.word) :=
  denied case6_0 case6_0_ok (by decide +kernel)
#print axioms forbidden_case6_0

theorem forbidden_case6_1 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_1.word) :=
  denied case6_1 case6_1_ok (by decide +kernel)
#print axioms forbidden_case6_1

theorem forbidden_case6_2 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_2.word) :=
  denied case6_2 case6_2_ok (by decide +kernel)
#print axioms forbidden_case6_2

theorem forbidden_case6_3 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_3.word) :=
  denied case6_3 case6_3_ok (by decide +kernel)
#print axioms forbidden_case6_3

theorem forbidden_case6_4 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_4.word) :=
  denied case6_4 case6_4_ok (by decide +kernel)
#print axioms forbidden_case6_4

theorem forbidden_case6_5 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_5.word) :=
  denied case6_5 case6_5_ok (by decide +kernel)
#print axioms forbidden_case6_5

theorem forbidden_case6_6 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_6.word) :=
  denied case6_6 case6_6_ok (by decide +kernel)
#print axioms forbidden_case6_6

theorem forbidden_case6_7 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_7.word) :=
  denied case6_7 case6_7_ok (by decide +kernel)
#print axioms forbidden_case6_7

theorem forbidden_case6_8 : ¬Realizable (Physical.label (n:=6) (k:=6) case6_8.word) :=
  denied case6_8 case6_8_ok (by decide +kernel)
#print axioms forbidden_case6_8

theorem forbidden_case7_0 : ¬Realizable (Physical.label (n:=7) (k:=6) case7_0.word) :=
  denied case7_0 case7_0_ok (by decide +kernel)
#print axioms forbidden_case7_0

theorem forbidden_case7_1 : ¬Realizable (Physical.label (n:=7) (k:=6) case7_1.word) :=
  denied case7_1 case7_1_ok (by decide +kernel)
#print axioms forbidden_case7_1

theorem forbidden_case7_2 : ¬Realizable (Physical.label (n:=7) (k:=6) case7_2.word) :=
  denied case7_2 case7_2_ok (by decide +kernel)
#print axioms forbidden_case7_2

theorem forbidden_case7_3 : ¬Realizable (Physical.label (n:=7) (k:=6) case7_3.word) :=
  denied case7_3 case7_3_ok (by decide +kernel)
#print axioms forbidden_case7_3

theorem forbidden_case7_4 : ¬Realizable (Physical.label (n:=7) (k:=6) case7_4.word) :=
  denied case7_4 case7_4_ok (by decide +kernel)
#print axioms forbidden_case7_4

end Erdos132.SixPacking.Pilot3
#print axioms Erdos132.SixPacking.Pilot3.denied
