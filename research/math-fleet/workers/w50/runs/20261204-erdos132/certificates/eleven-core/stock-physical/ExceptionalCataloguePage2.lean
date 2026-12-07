import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied113 : Impossible 5 4 306787392 := by
  apply impossible_of_catalogue 306787392 699280 (by decide +kernel)
  let j : Id := ⟨113,by decide⟩
  have encoded : codes j=699280 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied113

theorem denied116 : Impossible 5 3 306779144 := by
  apply impossible_of_catalogue 306779144 698756 (by decide +kernel)
  let j : Id := ⟨116,by decide⟩
  have encoded : codes j=698756 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied116

theorem denied117 : Impossible 5 4 459871240 := by
  apply impossible_of_catalogue 459871240 1042820 (by decide +kernel)
  let j : Id := ⟨117,by decide⟩
  have encoded : codes j=1042820 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied117

theorem denied118 : Impossible 5 4 325915656 := by
  apply impossible_of_catalogue 325915656 784772 (by decide +kernel)
  let j : Id := ⟨118,by decide⟩
  have encoded : codes j=784772 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied118

theorem denied121 : Impossible 5 3 155488840 := by
  apply impossible_of_catalogue 155488840 365908 (by decide +kernel)
  let j : Id := ⟨121,by decide⟩
  have encoded : codes j=365908 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied121

theorem denied122 : Impossible 5 3 172266056 := by
  apply impossible_of_catalogue 172266056 431444 (by decide +kernel)
  let j : Id := ⟨122,by decide⟩
  have encoded : codes j=431444 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied122

theorem denied124 : Impossible 5 3 306778696 := by
  apply impossible_of_catalogue 306778696 698708 (by decide +kernel)
  let j : Id := ⟨124,by decide⟩
  have encoded : codes j=698708 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied124

theorem denied131 : Impossible 5 3 155489352 := by
  apply impossible_of_catalogue 155489352 365972 (by decide +kernel)
  let j : Id := ⟨131,by decide⟩
  have encoded : codes j=365972 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied131

theorem denied132 : Impossible 5 3 306746440 := by
  apply impossible_of_catalogue 306746440 697748 (by decide +kernel)
  let j : Id := ⟨132,by decide⟩
  have encoded : codes j=697748 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied132

theorem denied133 : Impossible 5 4 157848648 := by
  apply impossible_of_catalogue 157848648 386452 (by decide +kernel)
  let j : Id := ⟨133,by decide⟩
  have encoded : codes j=386452 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied133

theorem denied134 : Impossible 5 4 308843592 := by
  apply impossible_of_catalogue 308843592 714132 (by decide +kernel)
  let j : Id := ⟨134,by decide⟩
  have encoded : codes j=714132 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied134

theorem denied135 : Impossible 5 3 595016 := by
  apply impossible_of_catalogue 595016 10644 (by decide +kernel)
  let j : Id := ⟨135,by decide⟩
  have encoded : codes j=10644 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied135

end Erdos132.FieldTables.Exceptional.Leaves
