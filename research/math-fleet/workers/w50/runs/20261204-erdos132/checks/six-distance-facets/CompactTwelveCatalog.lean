import CompactPhysicalR00Complete
import CompactRarityR00Closed
import CompactPhysicalR01Complete
import CompactRarityR01Closed
import CompactPhysicalR02Complete
import CompactRarityR02Closed
import CompactPhysicalR03Complete
import CompactRarityR03Closed
import CompactPhysicalR04Complete
import CompactRarityR04Closed
import CompactPhysicalR05Complete
import CompactRarityR05Closed
import CompactPhysicalR06Complete
import CompactRarityR06Closed
import CompactPhysicalR07Complete
import CompactRarityR07Closed
import CompactPhysicalR08Complete
import CompactRarityR08Closed
import CompactPhysicalR09Complete
import CompactRarityR09Closed
import CompactPhysicalR10Complete
import CompactRarityR10Closed
import CompactPhysicalR11Complete
import CompactRarityR11Closed
import CompactPhysicalR12Complete
import CompactRarityR12Closed
import CompactPhysicalR13Complete
import CompactRarityR13Closed
import CompactPhysicalR14Complete
import CompactRarityR14Closed
import CompactPhysicalR15Complete
import CompactRarityR15Closed
import CompactPhysicalR16Complete
import CompactRarityR16Closed
import CompactPhysicalR17Complete
import CompactRarityR17Closed
import CompactPhysicalR18Complete
import CompactRarityR18Closed
import CompactPhysicalR19Complete
import CompactRarityR19Closed
import CompactPhysicalR20Complete
import CompactRarityR20Closed
import CompactPhysicalR21Complete
import CompactRarityR21Closed
import CompactPhysicalR22Complete
import CompactRarityR22Closed
import CompactPhysicalR23Complete
import CompactRarityR23Closed
import CompactPhysicalR24Complete
import CompactRarityR24Closed
import CompactPhysicalR25Complete
import CompactRarityR25Closed
import CompactPhysicalR26Complete
import CompactRarityR26Closed
import CompactPhysicalR27Complete
import CompactRarityR27Closed
import CompactPhysicalR28Complete
import CompactRarityR28Closed
import CompactPhysicalR29Complete
import CompactRarityR29Closed
import CompactPhysicalR30Complete
import CompactRarityR30Closed
import CompactPhysicalR31Complete
import CompactRarityR31Closed
import CompactPhysicalR32Complete
import CompactRarityR32Closed
import CompactPhysicalR33Complete
import CompactRarityR33Closed
import CompactPhysicalR34Complete
import CompactRarityR34Closed
import CompactPhysicalR35Complete
import CompactRarityR35Closed
namespace Erdos132.TwelveCloud
open Erdos132.SevenPinGeometry
open Erdos132.CompactObservers (walk rare)
open Erdos132.SixPinExcluded (Every)

theorem complete_catalog :
    Every (fun i=>∃g : CompactPairRoot (Erdos132.SevenNormalization.word7 i),
      walk g.graph (rare 12) 5 [] g.graph.base=true) (List.range 36) :=
  ⟨⟨compactRoot0,Erdos132.CompactObservers.Class0.raw12⟩,
   ⟨compactRoot1,Erdos132.CompactObservers.Class1.raw12⟩,
   ⟨compactRoot2,Erdos132.CompactObservers.Class2.raw12⟩,
   ⟨compactRoot3,Erdos132.CompactObservers.Class3.raw12⟩,
   ⟨compactRoot4,Erdos132.CompactObservers.Class4.raw12⟩,
   ⟨compactRoot5,Erdos132.CompactObservers.Class5.raw12⟩,
   ⟨compactRoot6,Erdos132.CompactObservers.Class6.raw12⟩,
   ⟨compactRoot7,Erdos132.CompactObservers.Class7.raw12⟩,
   ⟨compactRoot8,Erdos132.CompactObservers.Class8.raw12⟩,
   ⟨compactRoot9,Erdos132.CompactObservers.Class9.raw12⟩,
   ⟨compactRoot10,Erdos132.CompactObservers.Class10.raw12⟩,
   ⟨compactRoot11,Erdos132.CompactObservers.Class11.raw12⟩,
   ⟨compactRoot12,Erdos132.CompactObservers.Class12.raw12⟩,
   ⟨compactRoot13,Erdos132.CompactObservers.Class13.raw12⟩,
   ⟨compactRoot14,Erdos132.CompactObservers.Class14.raw12⟩,
   ⟨compactRoot15,Erdos132.CompactObservers.Class15.raw12⟩,
   ⟨compactRoot16,Erdos132.CompactObservers.Class16.raw12⟩,
   ⟨compactRoot17,Erdos132.CompactObservers.Class17.raw12⟩,
   ⟨compactRoot18,Erdos132.CompactObservers.Class18.raw12⟩,
   ⟨compactRoot19,Erdos132.CompactObservers.Class19.raw12⟩,
   ⟨compactRoot20,Erdos132.CompactObservers.Class20.raw12⟩,
   ⟨compactRoot21,Erdos132.CompactObservers.Class21.raw12⟩,
   ⟨compactRoot22,Erdos132.CompactObservers.Class22.raw12⟩,
   ⟨compactRoot23,Erdos132.CompactObservers.Class23.raw12⟩,
   ⟨compactRoot24,Erdos132.CompactObservers.Class24.raw12⟩,
   ⟨compactRoot25,Erdos132.CompactObservers.Class25.raw12⟩,
   ⟨compactRoot26,Erdos132.CompactObservers.Class26.raw12⟩,
   ⟨compactRoot27,Erdos132.CompactObservers.Class27.raw12⟩,
   ⟨compactRoot28,Erdos132.CompactObservers.Class28.raw12⟩,
   ⟨compactRoot29,Erdos132.CompactObservers.Class29.raw12⟩,
   ⟨compactRoot30,Erdos132.CompactObservers.Class30.raw12⟩,
   ⟨compactRoot31,Erdos132.CompactObservers.Class31.raw12⟩,
   ⟨compactRoot32,Erdos132.CompactObservers.Class32.raw12⟩,
   ⟨compactRoot33,Erdos132.CompactObservers.Class33.raw12⟩,
   ⟨compactRoot34,Erdos132.CompactObservers.Class34.raw12⟩,
   ⟨compactRoot35,Erdos132.CompactObservers.Class35.raw12⟩,True.intro⟩

end Erdos132.TwelveCloud
#print axioms Erdos132.TwelveCloud.complete_catalog
