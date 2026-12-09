import E19FastPacked

namespace E19HardTwelveJoin

def Verified (rows : List (List Nat × Nat)) : Prop := ∀ row ∈ rows, E19Packed.good 12 row = true

theorem of_all {rows : List (List Nat × Nat)} (h : rows.all (E19Packed.good 12) = true) :
    Verified rows := List.all_eq_true.mp h

theorem append {a b : List (List Nat × Nat)} (left : Verified a) (right : Verified b) :
    Verified (a ++ b) := by
  intro row inside
  rcases List.mem_append.mp inside with ha | hb
  · exact left _ ha
  · exact right _ hb

end E19HardTwelveJoin
#print axioms E19HardTwelveJoin.of_all
#print axioms E19HardTwelveJoin.append
