import StarEdgeProof
import StarDerivedColumns
namespace E19Star

theorem matching_count : matchings.length = 9496 := structural_count

theorem column_at {j q i : Nat} (row : matchings[j]? = some q) (hi : i < 61) :
    (column i).testBit j = slot q i := by
  have inRange : j < matchings.length := (List.getElem?_eq_some_iff.mp row).1
  apply column_after_edges (by simpa only [structural_count] using inRange) _ hi
  intro e he
  exact slotEdge_at row he
end E19Star
