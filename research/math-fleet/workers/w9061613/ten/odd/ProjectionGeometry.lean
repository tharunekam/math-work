import DiagonalFilter
import TripleCoordinates
namespace PentominoShallowDiagonal

def decodeThree (v : Nat × Nat × Nat) : List Cell :=
  [PentominoTripleTable.coord v.1,PentominoTripleTable.coord v.2.1,PentominoTripleTable.coord v.2.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coordinates_agree : PentominoTripleTable.catalogue.toList.map decodeThree =
    (List.range 576).map triple := by decide +kernel

theorem listed_coordinates {a b k : Nat} (present : PentominoTripleTable.listed a b k=true) :
    ∃ j<576, triple j=[PentominoTripleTable.coord a,PentominoTripleTable.coord b,
        PentominoTripleTable.coord k] := by
  have member : (a,b,k)∈PentominoTripleTable.catalogue.toList := by
    simpa [PentominoTripleTable.listed] using present
  have copied := List.mem_map_of_mem (f:=decodeThree) member
  rw [coordinates_agree] at copied
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp copied
  exact ⟨j,List.mem_range.mp hj,eq⟩

def oriented (b : Bool) (x y : Nat) : Cell := if b then (y,x) else (x,y)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projection_bounds : ∀ (i : Fin 576) (b : Bool), projection i.val b<194 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projection_bits : ∀ (i : Fin 576) (b : Bool) (x : Fin 15) (y : Fin 5),
    (bits (projection i.val b) x.val).testBit y.val=true ↔ oriented b x.val y.val∈triple i.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem double_bits : ∀ (i : Fin 4) (x : Fin 15) (y : Fin 5),
    (bits (double i.val) x.val).testBit y.val=true ↔ (x.val,y.val)∈pair i.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point_bounds : (∀ i : Fin 576, (triple i.val).Nodup ∧ (triple i.val).length=3 ∧
    ∀ p∈triple i.val, p.1<15 ∧ p.2<15) ∧ (∀ i : Fin 4, (pair i.val).Nodup ∧
    (pair i.val).length=2 ∧ ∀ p∈pair i.val, p.1<15 ∧ p.2<15) := by
  decide +kernel

end PentominoShallowDiagonal
#print axioms PentominoShallowDiagonal.listed_coordinates
#print axioms PentominoShallowDiagonal.projection_bits
