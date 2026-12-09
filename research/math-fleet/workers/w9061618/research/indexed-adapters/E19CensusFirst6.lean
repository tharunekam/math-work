import E19IndexedRank6Coverage
import E19IndexedPrefix

namespace E19CensusDepth6
abbrev models : List (List Nat) := E19IndexedRank6.bank.rows
end E19CensusDepth6

namespace E19CensusFirst6
open E19Unordered E19CensusInduction

abbrev catalog := E19IndexedPrefix.catalog E19CensusFirst5.catalog 5 E19CensusDepth6.models

theorem covers {rows : List Nat} (legal : Legal rows) (distinct : rows.Nodup)
    (short : rows.length ≤ 6) : ∃ p ∈ catalog rows.length, Equivalent 12 rows p :=
  E19IndexedPrefix.extend E19CensusFirst5.covers E19IndexedRank6.covers legal distinct short

end E19CensusFirst6
#print axioms E19CensusFirst6.covers
