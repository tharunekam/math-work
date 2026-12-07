import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied136 : Impossible 5 3 304682056 := by
  apply impossible_of_catalogue 304682056 682388 (by decide +kernel)
  let j : Id := ⟨136,by decide⟩
  have encoded : codes j=682388 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied136

theorem denied139 : Impossible 5 3 306779208 := by
  apply impossible_of_catalogue 306779208 698772 (by decide +kernel)
  let j : Id := ⟨139,by decide⟩
  have encoded : codes j=698772 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied139

theorem denied143 : Impossible 5 4 443126856 := by
  apply impossible_of_catalogue 443126856 978324 (by decide +kernel)
  let j : Id := ⟨143,by decide⟩
  have encoded : codes j=978324 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied143

theorem denied146 : Impossible 5 3 155493448 := by
  apply impossible_of_catalogue 155493448 366228 (by decide +kernel)
  let j : Id := ⟨146,by decide⟩
  have encoded : codes j=366228 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied146

theorem denied147 : Impossible 5 4 157590600 := by
  apply impossible_of_catalogue 157590600 382612 (by decide +kernel)
  let j : Id := ⟨147,by decide⟩
  have encoded : codes j=382612 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied147

theorem denied149 : Impossible 5 3 304424008 := by
  apply impossible_of_catalogue 304424008 678548 (by decide +kernel)
  let j : Id := ⟨149,by decide⟩
  have encoded : codes j=678548 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied149

theorem denied150 : Impossible 5 3 306521160 := by
  apply impossible_of_catalogue 306521160 694932 (by decide +kernel)
  let j : Id := ⟨150,by decide⟩
  have encoded : codes j=694932 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied150

theorem denied151 : Impossible 5 4 308618312 := by
  apply impossible_of_catalogue 308618312 711316 (by decide +kernel)
  let j : Id := ⟨151,by decide⟩
  have encoded : codes j=711316 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied151

theorem denied154 : Impossible 5 3 290006088 := by
  apply impossible_of_catalogue 290006088 633492 (by decide +kernel)
  let j : Id := ⟨154,by decide⟩
  have encoded : codes j=633492 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied154

theorem denied155 : Impossible 5 4 325657672 := by
  apply impossible_of_catalogue 325657672 780948 (by decide +kernel)
  let j : Id := ⟨155,by decide⟩
  have encoded : codes j=780948 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied155

theorem denied157 : Impossible 5 4 894024 := by
  apply impossible_of_catalogue 894024 16020 (by decide +kernel)
  let j : Id := ⟨157,by decide⟩
  have encoded : codes j=16020 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied157

theorem denied158 : Impossible 5 4 321758280 := by
  apply impossible_of_catalogue 321758280 753300 (by decide +kernel)
  let j : Id := ⟨158,by decide⟩
  have encoded : codes j=753300 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied158

end Erdos132.FieldTables.Exceptional.Leaves
