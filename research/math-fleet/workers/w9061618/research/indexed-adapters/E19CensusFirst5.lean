import E19IndexedRank5Coverage

namespace E19CensusDepth5

abbrev models : List (List Nat) := E19IndexedRank5.bank.rows

end E19CensusDepth5

namespace E19CensusFirst5

open E19Unordered E19CensusInduction

def catalog (n : Nat) : List (List Nat) :=
  if n = 5 then E19CensusDepth5.models else E19CensusFirst4.catalog n

theorem covers {rows : List Nat} (legal : Legal rows) (distinct : rows.Nodup)
    (short : rows.length ≤ 5) : ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  by_cases small : rows.length ≤ 4
  · have ne : rows.length ≠ 5 := by omega
    simpa only [catalog, if_neg ne] using (E19CensusFirst4.covers legal distinct small)
  · cases rows with
    | nil => simp at small
    | cons m tail =>
      have five : (m :: tail).length = 5 := by omega
      have four : tail.length = 4 := by
        simp only [List.length_cons] at five
        omega
      simpa only [catalog, if_pos five, E19CensusDepth5.models] using
        (E19IndexedRank5.covers legal distinct four)

end E19CensusFirst5

#print axioms E19CensusFirst5.covers
