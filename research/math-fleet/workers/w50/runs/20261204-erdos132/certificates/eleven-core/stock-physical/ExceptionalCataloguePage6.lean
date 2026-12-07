import ExceptionalCatalogueTransfer
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.Coverage Erdos132.Coverage.Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem denied207 : Impossible 5 4 306816136 := by
  apply impossible_of_catalogue 306816136 700068 (by decide +kernel)
  let j : Id := ⟨207,by decide⟩
  have encoded : codes j=700068 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied207

theorem denied209 : Impossible 5 4 439198856 := by
  apply impossible_of_catalogue 439198856 949924 (by decide +kernel)
  let j : Id := ⟨209,by decide⟩
  have encoded : codes j=949924 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied209

theorem denied210 : Impossible 5 4 441296008 := by
  apply impossible_of_catalogue 441296008 966308 (by decide +kernel)
  let j : Id := ⟨210,by decide⟩
  have encoded : codes j=966308 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied210

theorem denied216 : Impossible 5 4 321729672 := by
  apply impossible_of_catalogue 321729672 752548 (by decide +kernel)
  let j : Id := ⟨216,by decide⟩
  have encoded : codes j=752548 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied216

theorem denied217 : Impossible 5 4 455947400 := by
  apply impossible_of_catalogue 455947400 1014692 (by decide +kernel)
  let j : Id := ⟨217,by decide⟩
  have encoded : codes j=1014692 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied217

theorem denied220 : Impossible 5 4 325923976 := by
  apply impossible_of_catalogue 325923976 785316 (by decide +kernel)
  let j : Id := ⟨220,by decide⟩
  have encoded : codes j=785316 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied220

theorem denied221 : Impossible 5 4 308917384 := by
  apply impossible_of_catalogue 308917384 716708 (by decide +kernel)
  let j : Id := ⟨221,by decide⟩
  have encoded : codes j=716708 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied221

theorem denied224 : Impossible 5 4 325956744 := by
  apply impossible_of_catalogue 325956744 786340 (by decide +kernel)
  let j : Id := ⟨224,by decide⟩
  have encoded : codes j=786340 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied224

theorem denied225 : Impossible 5 4 174364296 := by
  apply impossible_of_catalogue 174364296 447972 (by decide +kernel)
  let j : Id := ⟨225,by decide⟩
  have encoded : codes j=447972 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied225

theorem denied226 : Impossible 5 4 308876936 := by
  apply impossible_of_catalogue 308876936 715236 (by decide +kernel)
  let j : Id := ⟨226,by decide⟩
  have encoded : codes j=715236 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied226

theorem denied229 : Impossible 5 4 458036872 := by
  apply impossible_of_catalogue 458036872 1030628 (by decide +kernel)
  let j : Id := ⟨229,by decide⟩
  have encoded : codes j=1030628 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied229

theorem denied230 : Impossible 5 4 174921352 := by
  apply impossible_of_catalogue 174921352 457188 (by decide +kernel)
  let j : Id := ⟨230,by decide⟩
  have encoded : codes j=457188 := by decide +kernel
  have count : sites j=5 := by decide +kernel
  have denied := AlgebraicCatalogue.excluded_unrealizable j (by decide +kernel)
  simpa only [count,encoded] using denied
#print axioms denied230

end Erdos132.FieldTables.Exceptional.Leaves
