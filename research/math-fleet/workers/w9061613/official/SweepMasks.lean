import PhysicalSweep
import SectorEncoding

namespace PentominoPhysical

open PentominoSector18.Encode (gather gather_bit)

/-- The low `w` cells of a physical row, in the same bit order used by the
strip transducer. Width `depth+2` retains all transverse overhangs. -/
noncomputable def rowMask (w row : Nat) (P : Nat × Nat → Prop) : Nat := by
  classical
  exact gather (fun j => decide (P (row,j))) w

theorem rowMask_bit (w row j : Nat) (P : Nat × Nat → Prop) :
    (rowMask w row P).testBit j = true ↔ j<w ∧ P (row,j) := by
  classical
  simp [rowMask,gather_bit]

theorem rowMask_congr (w row : Nat) {P Q : Nat × Nat → Prop}
    (eq : ∀ j, P (row,j) ↔ Q (row,j)) :
    rowMask w row P = rowMask w row Q := by
  classical
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : P (row,j)
  · have h' := (eq j).mp h
    simp [rowMask,gather_bit,h,h']
  · have h' : ¬ Q (row,j) := fun q => h ((eq j).mpr q)
    simp [rowMask,gather_bit,h,h']

theorem rowMask_union (w row : Nat) (P Q : Nat × Nat → Prop) :
    rowMask w row (fun p => P p ∨ Q p) = rowMask w row P ||| rowMask w row Q := by
  classical
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hw : j<w <;> by_cases hp : P (row,j) <;> by_cases hq : Q (row,j) <;>
    simp [rowMask,gather_bit,hw,hp,hq]

theorem rowMask_disjoint (w row : Nat) (P Q : Nat × Nat → Prop)
    (apart : ∀ j, P (row,j) → ¬ Q (row,j)) :
    rowMask w row P &&& rowMask w row Q = 0 := by
  classical
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hp : P (row,j)
  · have hq := apart j hp
    simp [rowMask,gather_bit,hp,hq]
  · simp [rowMask,gather_bit,hp]

theorem rowMask_next {n : Nat} (active : Slot n → Prop) (d k row : Nat) :
    rowMask (d+2) row (earlier active d (k+1)) =
    rowMask (d+2) row (earlier active d k) ||| rowMask (d+2) row (anchored active d k) := by
  rw [← rowMask_union]
  apply rowMask_congr
  intro j
  exact earlier_succ active (row,j)

theorem incoming_far_zero {n : Nat} (active : Slot n → Prop) (d k : Nat) :
    rowMask (d+2) (k+2) (earlier active d k)=0 := by
  classical
  apply Nat.eq_of_testBit_eq
  intro j
  have absent := earlier_future_empty (n:=n) (depth:=d) (cut:=k) (j:=j) active
  simp [rowMask,gather_bit,absent]

/-- The genuine two-row output of a cut consists of retained incoming cells
and the three rows of the newly selected anchors. The third incoming row is
always empty, independently of the side length or the corner pattern. -/
theorem output_frontier {n : Nat} (active : Slot n → Prop) (d k : Nat) :
    (rowMask (d+2) (k+1) (earlier active d (k+1)),
     rowMask (d+2) (k+2) (earlier active d (k+1))) =
    (rowMask (d+2) (k+1) (earlier active d k) ||| rowMask (d+2) (k+1) (anchored active d k),
     rowMask (d+2) (k+2) (anchored active d k)) := by
  rw [rowMask_next active d k (k+1),rowMask_next active d k (k+2),incoming_far_zero] <;> simp

/-- If the holes complement the supports of the old and new tiles, their
three masks collectively cover every mandatory cell of the current row. -/
theorem row_covered (d k : Nat) (old fresh holes : Nat × Nat → Prop)
    (condition : ∀ j<d, holes (k,j) ↔ ¬(old (k,j) ∨ fresh (k,j))) :
    (rowMask (d+2) k old ||| rowMask (d+2) k fresh ||| rowMask d k holes) &&&
      (2^d-1) = 2^d-1 := by
  classical
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hd : j<d
  · have hw : j<d+2 := by omega
    have eq := condition j hd
    by_cases ho : old (k,j) <;> by_cases hf : fresh (k,j) <;>
      simp_all [rowMask,gather_bit,Nat.testBit_two_pow_sub_one]
  · simp [Nat.testBit_two_pow_sub_one,hd]

end PentominoPhysical

#print axioms PentominoPhysical.rowMask_disjoint
#print axioms PentominoPhysical.output_frontier
#print axioms PentominoPhysical.row_covered
