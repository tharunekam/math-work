import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied160 : Impossible 5 4 443393096 := by
  apply impossible_of_catalogue 443393096 982676 (by decide +kernel)
  let j : Id := ⟨160,by decide⟩
  have encoded : codes j=982676 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied160

theorem denied161 : Impossible 5 4 325952584 := by
  apply impossible_of_catalogue 325952584 786068 (by decide +kernel)
  let j : Id := ⟨161,by decide⟩
  have encoded : codes j=786068 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied161

theorem denied162 : Impossible 5 4 323826760 := by
  apply impossible_of_catalogue 323826760 768916 (by decide +kernel)
  let j : Id := ⟨162,by decide⟩
  have encoded : codes j=768916 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied162

theorem denied163 : Impossible 5 4 438940744 := by
  apply impossible_of_catalogue 438940744 946068 (by decide +kernel)
  let j : Id := ⟨163,by decide⟩
  have encoded : codes j=946068 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied163

theorem denied167 : Impossible 5 3 136618120 := by
  apply impossible_of_catalogue 136618120 284196 (by decide +kernel)
  let j : Id := ⟨167,by decide⟩
  have encoded : codes j=284196 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied167

theorem denied170 : Impossible 5 4 453812360 := by
  apply impossible_of_catalogue 453812360 996900 (by decide +kernel)
  let j : Id := ⟨170,by decide⟩
  have encoded : codes j=996900 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied170

theorem denied171 : Impossible 5 4 409772168 := by
  apply impossible_of_catalogue 409772168 849444 (by decide +kernel)
  let j : Id := ⟨171,by decide⟩
  have encoded : codes j=849444 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied171

theorem denied172 : Impossible 5 4 460103816 := by
  apply impossible_of_catalogue 460103816 1046052 (by decide +kernel)
  let j : Id := ⟨172,by decide⟩
  have encoded : codes j=1046052 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied172

theorem denied176 : Impossible 5 3 172270216 := by
  apply impossible_of_catalogue 172270216 431716 (by decide +kernel)
  let j : Id := ⟨176,by decide⟩
  have encoded : codes j=431716 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied176

theorem denied178 : Impossible 5 4 292070024 := by
  apply impossible_of_catalogue 292070024 648804 (by decide +kernel)
  let j : Id := ⟨178,by decide⟩
  have encoded : codes j=648804 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied178

theorem denied179 : Impossible 5 4 458007176 := by
  apply impossible_of_catalogue 458007176 1029732 (by decide +kernel)
  let j : Id := ⟨179,by decide⟩
  have encoded : codes j=1029732 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied179

theorem denied180 : Impossible 5 4 460104328 := by
  apply impossible_of_catalogue 460104328 1046116 (by decide +kernel)
  let j : Id := ⟨180,by decide⟩
  have encoded : codes j=1046116 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied180

end Erdos132.FieldTables.Exceptional.Leaves
