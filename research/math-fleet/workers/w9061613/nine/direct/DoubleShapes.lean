import DoubleData
namespace PentominoDirectDouble

def tilesAt (i j a b : Nat) : List Nat :=
  [17*(i+2*a)+j,17*(i+2*a)+j+1,17*(i+2*a)+j+2,
   17*i+(j+2*b),17*(i+1)+(j+2*b),17*(i+2)+(j+2*b)]

def tileMask (i j a b : Nat) : Nat :=
  2^(17*(i+2*a)+j) ||| 2^(17*(i+2*a)+j+1) ||| 2^(17*(i+2*a)+j+2) |||
  2^(17*i+(j+2*b)) ||| 2^(17*(i+1)+(j+2*b)) ||| 2^(17*(i+2)+(j+2*b))

theorem tilesAt_test (i j a b p : Nat) :
    (tileMask i j a b).testBit p=true ↔ p∈tilesAt i j a b := by
  simp [tileMask,tilesAt,Nat.testBit_two_pow] <;> omega

/-- The concrete incidence table contains all five points of all 900 anchor
orientations whenever such a point belongs to the mandatory open corner. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem ways_complete : ∀ (i j : Fin 15) (a b : Fin 2),
    (tilesAt i.val j.val a.val b.val).all (fun p =>
      !core p || decide (tileMask i.val j.val a.val b.val∈ways p))=true := by decide +kernel

theorem mask_in_ways {i j a b p : Nat} (hi : i<15) (hj : j<15) (ha : a<2) (hb : b<2)
    (required : core p=true) (bit : (tileMask i j a b).testBit p=true) :
    tileMask i j a b∈ways p := by
  have ok := ways_complete ⟨i,hi⟩ ⟨j,hj⟩ ⟨a,ha⟩ ⟨b,hb⟩
  have here := List.all_eq_true.mp ok p ((tilesAt_test i j a b p).mp bit)
  simpa [required] using here

theorem marked_bit (a b p : Nat) :
    (marked a b).testBit p=true ↔ p=point a ∨ p=point b := by
  simp [marked,Nat.testBit_two_pow] <;> omega

theorem point_coords {i : Nat} (p : Nat) (row : p/17=i/9) (col : p%17=i%9) : p=point i := by
  unfold point
  omega

end PentominoDirectDouble

#print axioms PentominoDirectDouble.ways_complete
#print axioms PentominoDirectDouble.marked_bit
