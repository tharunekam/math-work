import E19CensusOrder
import E19CensusFirst6

namespace E19UnorderedSix
open E19CensusOrder E19Unordered

theorem covers {rows : List Nat} (geometry : Geometry rows) (small : rows.length ≤ 6) :
    ∃ p ∈ E19CensusFirst6.catalog rows.length, Equivalent 12 rows p :=
  of_legal E19CensusFirst6.covers geometry small

end E19UnorderedSix
#print axioms E19UnorderedSix.covers
