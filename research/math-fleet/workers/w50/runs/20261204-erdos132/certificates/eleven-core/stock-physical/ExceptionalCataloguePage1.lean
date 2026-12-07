import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied73 : Impossible 5 3 289965120 := by
  apply impossible_of_catalogue 289965120 631952 (by decide +kernel)
  let j : Id := ⟨73,by decide⟩
  have encoded : codes j=631952 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied73

theorem denied84 : Impossible 5 3 306254912 := by
  apply impossible_of_catalogue 306254912 690576 (by decide +kernel)
  let j : Id := ⟨84,by decide⟩
  have encoded : codes j=690576 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied84

theorem denied87 : Impossible 5 3 289739840 := by
  apply impossible_of_catalogue 289739840 629136 (by decide +kernel)
  let j : Id := ⟨87,by decide⟩
  have encoded : codes j=629136 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied87

theorem denied90 : Impossible 5 3 306517056 := by
  apply impossible_of_catalogue 306517056 694672 (by decide +kernel)
  let j : Id := ⟨90,by decide⟩
  have encoded : codes j=694672 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied90

theorem denied92 : Impossible 5 3 38343744 := by
  apply impossible_of_catalogue 38343744 174480 (by decide +kernel)
  let j : Id := ⟨92,by decide⟩
  have encoded : codes j=174480 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied92

theorem denied94 : Impossible 5 3 306779200 := by
  apply impossible_of_catalogue 306779200 698768 (by decide +kernel)
  let j : Id := ⟨94,by decide⟩
  have encoded : codes j=698768 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied94

theorem denied103 : Impossible 5 4 460104768 := by
  apply impossible_of_catalogue 460104768 1046160 (by decide +kernel)
  let j : Id := ⟨103,by decide⟩
  have encoded : codes j=1046160 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied103

theorem denied104 : Impossible 5 3 306521152 := by
  apply impossible_of_catalogue 306521152 694928 (by decide +kernel)
  let j : Id := ⟨104,by decide⟩
  have encoded : codes j=694928 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied104

theorem denied105 : Impossible 5 4 537664 := by
  apply impossible_of_catalogue 537664 9104 (by decide +kernel)
  let j : Id := ⟨105,by decide⟩
  have encoded : codes j=9104 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied105

theorem denied106 : Impossible 5 4 4731968 := by
  apply impossible_of_catalogue 4731968 41872 (by decide +kernel)
  let j : Id := ⟨106,by decide⟩
  have encoded : codes j=41872 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied106

theorem denied109 : Impossible 5 4 443331648 := by
  apply impossible_of_catalogue 443331648 980880 (by decide +kernel)
  let j : Id := ⟨109,by decide⟩
  have encoded : codes j=980880 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied109

theorem denied110 : Impossible 5 4 306263104 := by
  apply impossible_of_catalogue 306263104 691088 (by decide +kernel)
  let j : Id := ⟨110,by decide⟩
  have encoded : codes j=691088 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied110

end Erdos132.FieldTables.Exceptional.Leaves
