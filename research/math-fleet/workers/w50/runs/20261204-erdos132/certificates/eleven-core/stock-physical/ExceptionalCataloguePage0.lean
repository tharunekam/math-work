import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied0 : Impossible 4 1 0 := by
  apply impossible_of_catalogue 0 0 (by decide +kernel)
  let j : Id := ⟨0,by decide⟩
  have encoded : codes j=0 := by decide +kernel
  have count : sites j=4 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied0

theorem denied28 : Impossible 5 3 172560896 := by
  apply impossible_of_catalogue 172560896 436544 (by decide +kernel)
  let j : Id := ⟨28,by decide⟩
  have encoded : codes j=436544 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied28

theorem denied32 : Impossible 5 2 4160 := by
  apply impossible_of_catalogue 4160 272 (by decide +kernel)
  let j : Id := ⟨32,by decide⟩
  have encoded : codes j=272 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied32

theorem denied40 : Impossible 5 4 460169280 := by
  apply impossible_of_catalogue 460169280 1048080 (by decide +kernel)
  let j : Id := ⟨40,by decide⟩
  have encoded : codes j=1048080 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied40

theorem denied47 : Impossible 5 2 153358912 := by
  apply impossible_of_catalogue 153358912 348496 (by decide +kernel)
  let j : Id := ⟨47,by decide⟩
  have encoded : codes j=348496 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied47

theorem denied60 : Impossible 5 3 306487872 := by
  apply impossible_of_catalogue 306487872 693840 (by decide +kernel)
  let j : Id := ⟨60,by decide⟩
  have encoded : codes j=693840 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied60

theorem denied64 : Impossible 5 4 325886528 := by
  apply impossible_of_catalogue 325886528 783952 (by decide +kernel)
  let j : Id := ⟨64,by decide⟩
  have encoded : codes j=783952 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied64

theorem denied66 : Impossible 5 3 155525696 := by
  apply impossible_of_catalogue 155525696 367184 (by decide +kernel)
  let j : Id := ⟨66,by decide⟩
  have encoded : codes j=367184 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied66

theorem denied67 : Impossible 5 3 153690688 := by
  apply impossible_of_catalogue 153690688 354896 (by decide +kernel)
  let j : Id := ⟨67,by decide⟩
  have encoded : codes j=354896 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied67

theorem denied69 : Impossible 5 4 292364864 := by
  apply impossible_of_catalogue 292364864 653904 (by decide +kernel)
  let j : Id := ⟨69,by decide⟩
  have encoded : codes j=653904 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied69

theorem denied70 : Impossible 5 4 325919296 := by
  apply impossible_of_catalogue 325919296 784976 (by decide +kernel)
  let j : Id := ⟨70,by decide⟩
  have encoded : codes j=784976 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied70

theorem denied72 : Impossible 5 4 325952064 := by
  apply impossible_of_catalogue 325952064 786000 (by decide +kernel)
  let j : Id := ⟨72,by decide⟩
  have encoded : codes j=786000 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied72

end Erdos132.FieldTables.Exceptional.Leaves
