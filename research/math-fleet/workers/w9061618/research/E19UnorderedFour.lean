import E19CensusOrder
import E19CensusFirst4

namespace E19UnorderedFour
open E19CensusOrder E19Unordered

/-- Every duplicate-free, pairwise linear list of at most four large lines
on twelve points, whose sizes lie in [3,5] and whose loss is at most 23,
has an isomorphic representative in the explicitly checked finite catalogue.
The input rows may be presented in any order. -/
theorem covers {rows : List Nat} (geometry : Geometry rows) (small : rows.length ≤ 4) :
    ∃ p ∈ E19CensusFirst4.catalog rows.length, Equivalent 12 rows p :=
  of_legal E19CensusFirst4.covers geometry small

end E19UnorderedFour
#print axioms E19UnorderedFour.covers
