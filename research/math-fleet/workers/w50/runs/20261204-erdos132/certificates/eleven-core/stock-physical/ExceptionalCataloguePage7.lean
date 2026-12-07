import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied231 : Impossible 5 4 443356808 := by
  apply impossible_of_catalogue 443356808 981476 (by decide +kernel)
  let j : Id := ⟨231,by decide⟩
  have encoded : codes j=981476 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied231

theorem denied232 : Impossible 5 4 460134024 := by
  apply impossible_of_catalogue 460134024 1047012 (by decide +kernel)
  let j : Id := ⟨232,by decide⟩
  have encoded : codes j=1047012 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied232

theorem denied234 : Impossible 5 4 191145608 := by
  apply impossible_of_catalogue 191145608 513764 (by decide +kernel)
  let j : Id := ⟨234,by decide⟩
  have encoded : codes j=513764 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied234

theorem denied235 : Impossible 5 4 325625480 := by
  apply impossible_of_catalogue 325625480 780004 (by decide +kernel)
  let j : Id := ⟨235,by decide⟩
  have encoded : codes j=780004 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied235

theorem denied239 : Impossible 5 4 438937224 := by
  apply impossible_of_catalogue 438937224 945892 (by decide +kernel)
  let j : Id := ⟨239,by decide⟩
  have encoded : codes j=945892 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied239

theorem denied242 : Impossible 5 4 460170888 := by
  apply impossible_of_catalogue 460170888 1048292 (by decide +kernel)
  let j : Id := ⟨242,by decide⟩
  have encoded : codes j=1048292 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied242

theorem denied244 : Impossible 5 4 151565960 := by
  apply impossible_of_catalogue 151565960 337892 (by decide +kernel)
  let j : Id := ⟨244,by decide⟩
  have encoded : codes j=337892 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied244

theorem denied245 : Impossible 5 4 302560904 := by
  apply impossible_of_catalogue 302560904 665572 (by decide +kernel)
  let j : Id := ⟨245,by decide⟩
  have encoded : codes j=665572 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied245

theorem denied250 : Impossible 5 4 460142216 := by
  apply impossible_of_catalogue 460142216 1047524 (by decide +kernel)
  let j : Id := ⟨250,by decide⟩
  have encoded : codes j=1047524 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied250

theorem denied251 : Impossible 5 4 457553544 := by
  apply impossible_of_catalogue 457553544 1023972 (by decide +kernel)
  let j : Id := ⟨251,by decide⟩
  have encoded : codes j=1023972 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied251

theorem denied253 : Impossible 5 4 439203464 := by
  apply impossible_of_catalogue 439203464 950244 (by decide +kernel)
  let j : Id := ⟨253,by decide⟩
  have encoded : codes j=950244 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied253

theorem denied2792 : Impossible 6 4 10036416684104 := by
  apply impossible_of_catalogue 10036416684104 708131348 (by decide +kernel)
  let j : Id := ⟨2792,by decide⟩
  have encoded : codes j=708131348 := by decide +kernel
  have denied := SixForbidden.all_impossible j (by decide +kernel) (by decide +kernel)
  simpa only [encoded] using denied
#print axioms denied2792

end Erdos132.FieldTables.Exceptional.Leaves
