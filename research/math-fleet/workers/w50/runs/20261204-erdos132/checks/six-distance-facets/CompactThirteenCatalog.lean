import SixCloudObstruction
import TwoTripleObstructions
import CompactPhysicalR00Complete
import CompactThirteenR00Closed
import CompactPhysicalR01Complete
import CompactThirteenR01Closed
import CompactPhysicalR02Complete
import CompactThirteenR02Closed
import CompactPhysicalR03Complete
import CompactThirteenR03Closed
import CompactPhysicalR04Complete
import CompactThirteenR04Closed
import CompactPhysicalR05Complete
import CompactThirteenR05Closed
import CompactPhysicalR06Complete
import CompactThirteenR06Closed
import CompactPhysicalR07Complete
import CompactThirteenR07Closed
import CompactPhysicalR08Complete
import CompactThirteenR08Closed
import CompactPhysicalR09Complete
import CompactThirteenR09Closed
import CompactPhysicalR10Complete
import CompactThirteenR10Closed
import CompactPhysicalR11Complete
import CompactThirteenR11Closed
import CompactPhysicalR12Complete
import CompactThirteenR12Closed
import CompactPhysicalR13Complete
import CompactThirteenR13Closed
import CompactPhysicalR14Complete
import CompactThirteenR14Closed
import CompactPhysicalR15Complete
import CompactThirteenR15Closed
import CompactPhysicalR16Complete
import CompactThirteenR16Closed
import CompactPhysicalR17Complete
import CompactThirteenR17Closed
import CompactPhysicalR18Complete
import CompactThirteenR18Closed
import CompactPhysicalR19Complete
import CompactThirteenR19Closed
import CompactPhysicalR20Complete
import CompactThirteenR20Closed
import CompactPhysicalR21Complete
import CompactThirteenR21Closed
import CompactPhysicalR22Complete
import CompactThirteenR22Closed
import CompactPhysicalR23Complete
import CompactThirteenR23Closed
import CompactPhysicalR24Complete
import CompactThirteenR24Closed
import CompactPhysicalR25Complete
import CompactThirteenR25Closed
import CompactPhysicalR26Complete
import CompactThirteenR26Closed
import CompactPhysicalR27Complete
import CompactThirteenR27Closed
import CompactPhysicalR28Complete
import CompactThirteenR28Closed
import CompactPhysicalR29Complete
import CompactThirteenR29Closed
import CompactPhysicalR30Complete
import CompactThirteenR30Closed
import CompactPhysicalR31Complete
import CompactThirteenR31Closed
import CompactPhysicalR32Complete
import CompactThirteenR32Closed
import CompactPhysicalR33Complete
import CompactThirteenR33Closed
import CompactPhysicalR34Complete
import CompactThirteenR34Closed
import CompactPhysicalR35Complete
import CompactThirteenR35Closed

namespace Erdos132.SmallThirteen
open Erdos132.SevenPinGeometry
open Erdos132.SixPinExcluded (Every)

def root0 : Certified (Erdos132.SevenNormalization.word7 0) where
  geometry:=compactRoot0
  cut:=firstCut
  complete:=Erdos132.CompactObservers.Class0.noSix
  sound:=by
    intro a b c ab ac bc hits edge1 edge2 edge3
    have cases : (a=5202 ∧ b=16702 ∧ c=25642) ∨ (a=5852 ∧ b=16852 ∧ c=28772) := of_decide_eq_true hits
    rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · change some 2=some ab at edge1
      change some 4=some ac at edge2
      change some 4=some bc at edge3
      have v1:=Option.some.inj edge1
      have v2:=Option.some.inj edge2
      have v3:=Option.some.inj edge3
      subst ab
      subst ac
      subst bc
      exact forbidden0
    · change some 2=some ab at edge1
      change some 3=some ac at edge2
      change some 3=some bc at edge3
      have v1:=Option.some.inj edge1
      have v2:=Option.some.inj edge2
      have v3:=Option.some.inj edge3
      subst ab
      subst ac
      subst bc
      exact forbidden1

private def standard {w : Nat} (g : CompactPairRoot w) (green : escape g.graph noCut 6 []=true) : Certified w where
  geometry:=g
  cut:=noCut
  sound:=by intro _ _ _ _ _ _ impossible;cases impossible
  complete:=green

theorem all_roots : Every (fun i=>Nonempty (Certified (Erdos132.SevenNormalization.word7 i))) (List.range 36) :=
  ⟨⟨root0⟩,⟨standard compactRoot1 Erdos132.CompactObservers.Class1.noSix⟩,
   ⟨standard compactRoot2 Erdos132.CompactObservers.Class2.noSix⟩,
   ⟨standard compactRoot3 Erdos132.CompactObservers.Class3.noSix⟩,
   ⟨standard compactRoot4 Erdos132.CompactObservers.Class4.noSix⟩,
   ⟨standard compactRoot5 Erdos132.CompactObservers.Class5.noSix⟩,
   ⟨standard compactRoot6 Erdos132.CompactObservers.Class6.noSix⟩,
   ⟨standard compactRoot7 Erdos132.CompactObservers.Class7.noSix⟩,
   ⟨standard compactRoot8 Erdos132.CompactObservers.Class8.noSix⟩,
   ⟨standard compactRoot9 Erdos132.CompactObservers.Class9.noSix⟩,
   ⟨standard compactRoot10 Erdos132.CompactObservers.Class10.noSix⟩,
   ⟨standard compactRoot11 Erdos132.CompactObservers.Class11.noSix⟩,
   ⟨standard compactRoot12 Erdos132.CompactObservers.Class12.noSix⟩,
   ⟨standard compactRoot13 Erdos132.CompactObservers.Class13.noSix⟩,
   ⟨standard compactRoot14 Erdos132.CompactObservers.Class14.noSix⟩,
   ⟨standard compactRoot15 Erdos132.CompactObservers.Class15.noSix⟩,
   ⟨standard compactRoot16 Erdos132.CompactObservers.Class16.noSix⟩,
   ⟨standard compactRoot17 Erdos132.CompactObservers.Class17.noSix⟩,
   ⟨standard compactRoot18 Erdos132.CompactObservers.Class18.noSix⟩,
   ⟨standard compactRoot19 Erdos132.CompactObservers.Class19.noSix⟩,
   ⟨standard compactRoot20 Erdos132.CompactObservers.Class20.noSix⟩,
   ⟨standard compactRoot21 Erdos132.CompactObservers.Class21.noSix⟩,
   ⟨standard compactRoot22 Erdos132.CompactObservers.Class22.noSix⟩,
   ⟨standard compactRoot23 Erdos132.CompactObservers.Class23.noSix⟩,
   ⟨standard compactRoot24 Erdos132.CompactObservers.Class24.noSix⟩,
   ⟨standard compactRoot25 Erdos132.CompactObservers.Class25.noSix⟩,
   ⟨standard compactRoot26 Erdos132.CompactObservers.Class26.noSix⟩,
   ⟨standard compactRoot27 Erdos132.CompactObservers.Class27.noSix⟩,
   ⟨standard compactRoot28 Erdos132.CompactObservers.Class28.noSix⟩,
   ⟨standard compactRoot29 Erdos132.CompactObservers.Class29.noSix⟩,
   ⟨standard compactRoot30 Erdos132.CompactObservers.Class30.noSix⟩,
   ⟨standard compactRoot31 Erdos132.CompactObservers.Class31.noSix⟩,
   ⟨standard compactRoot32 Erdos132.CompactObservers.Class32.noSix⟩,
   ⟨standard compactRoot33 Erdos132.CompactObservers.Class33.noSix⟩,
   ⟨standard compactRoot34 Erdos132.CompactObservers.Class34.noSix⟩,
   ⟨standard compactRoot35 Erdos132.CompactObservers.Class35.noSix⟩,True.intro⟩

end Erdos132.SmallThirteen
#print axioms Erdos132.SmallThirteen.all_roots
