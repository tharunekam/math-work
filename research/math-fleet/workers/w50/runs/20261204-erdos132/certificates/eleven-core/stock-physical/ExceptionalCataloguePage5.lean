import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied182 : Impossible 5 4 455975560 := by
  apply impossible_of_catalogue 455975560 1015396 (by decide +kernel)
  let j : Id := ⟨182,by decide⟩
  have encoded : codes j=1015396 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied182

theorem denied183 : Impossible 5 4 174437000 := by
  apply impossible_of_catalogue 174437000 450404 (by decide +kernel)
  let j : Id := ⟨183,by decide⟩
  have encoded : codes j=450404 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied183

theorem denied188 : Impossible 5 3 304682120 := by
  apply impossible_of_catalogue 304682120 682404 (by decide +kernel)
  let j : Id := ⟨188,by decide⟩
  have encoded : codes j=682404 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied188

theorem denied189 : Impossible 5 3 172561544 := by
  apply impossible_of_catalogue 172561544 436644 (by decide +kernel)
  let j : Id := ⟨189,by decide⟩
  have encoded : codes j=436644 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied189

theorem denied190 : Impossible 5 3 306779272 := by
  apply impossible_of_catalogue 306779272 698788 (by decide +kernel)
  let j : Id := ⟨190,by decide⟩
  have encoded : codes j=698788 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied190

theorem denied191 : Impossible 5 4 459871368 := by
  apply impossible_of_catalogue 459871368 1042852 (by decide +kernel)
  let j : Id := ⟨191,by decide⟩
  have encoded : codes j=1042852 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied191

theorem denied195 : Impossible 5 3 289940616 := by
  apply impossible_of_catalogue 289940616 631460 (by decide +kernel)
  let j : Id := ⟨195,by decide⟩
  have encoded : codes j=631460 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied195

theorem denied197 : Impossible 5 4 325624968 := by
  apply impossible_of_catalogue 325624968 779940 (by decide +kernel)
  let j : Id := ⟨197,by decide⟩
  have encoded : codes j=779940 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied197

theorem denied198 : Impossible 5 3 302326920 := by
  apply impossible_of_catalogue 302326920 662180 (by decide +kernel)
  let j : Id := ⟨198,by decide⟩
  have encoded : codes j=662180 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied198

theorem denied201 : Impossible 5 3 304686216 := by
  apply impossible_of_catalogue 304686216 682660 (by decide +kernel)
  let j : Id := ⟨201,by decide⟩
  have encoded : codes j=682660 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied201

theorem denied203 : Impossible 5 4 441001096 := by
  apply impossible_of_catalogue 441001096 961188 (by decide +kernel)
  let j : Id := ⟨203,by decide⟩
  have encoded : codes j=961188 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied203

theorem denied204 : Impossible 5 4 309142664 := by
  apply impossible_of_catalogue 309142664 719524 (by decide +kernel)
  let j : Id := ⟨204,by decide⟩
  have encoded : codes j=719524 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied204

end Erdos132.FieldTables.Exceptional.Leaves
