import PackingSymmetries
namespace PentominoPhysical
open OMA.S_oeis_a214294

def coordinate (n : Nat) (s : Bool) (x : Nat) :=
  if s && decide (x<n) then n-1-x else x

def frame (n : Nat) (s t : Bool) (p : Nat × Nat) :=
  (coordinate n s p.1,coordinate n t p.2)

theorem coord_board (n : Nat) (s : Bool) (x : Nat) : coordinate n s x<n ↔ x<n := by
  by_cases h : x<n <;> cases s <;> simp [coordinate,h] <;> omega

theorem coord_inv (n : Nat) (s : Bool) (x : Nat) : coordinate n s (coordinate n s x)=x := by
  by_cases h : x<n
  · have v : n-1-x<n := by omega
    cases s <;> simp [coordinate,h,v] <;> omega
  · cases s <;> simp [coordinate,h]

theorem coord_flip {n x : Nat} (s : Bool) (h : x<n) :
    coordinate n s (n-1-x)=coordinate n (!s) x := by
  have v : n-1-x<n := by omega
  cases s <;> simp [coordinate,h,v] <;> omega

theorem frame_inv (n : Nat) (s t : Bool) : Function.Involutive (frame n s t) := by
  rintro ⟨x,y⟩
  simp [frame,coord_inv]

def orientSlot {n : Nat} (s t : Bool) (q : Slot n) : Slot n :=
  (⟨PentominoRectangularSector.anchor n s q.1.val,by
      have h := q.1.isLt; cases s <;> simp [PentominoRectangularSector.anchor] <;> omega⟩,
   ⟨PentominoRectangularSector.anchor n t q.2.1.val,by
      have h := q.2.1.isLt; cases t <;> simp [PentominoRectangularSector.anchor] <;> omega⟩,
   ⟨PentominoRectangularSector.arm s q.2.2.1.val,by
      have h := q.2.2.1.isLt; cases s <;> simp [PentominoRectangularSector.arm] <;> omega⟩,
   ⟨PentominoRectangularSector.arm t q.2.2.2.val,by
      have h := q.2.2.2.isLt; cases t <;> simp [PentominoRectangularSector.arm] <;> omega⟩)

theorem frame_membership {n : Nat} (s t : Bool) (q : Slot n) (p : Nat × Nat) :
    p∈footprint q ↔ frame n s t p∈footprint (orientSlot s t q) := by
  rcases p with ⟨x,y⟩
  have onGrid (hx : x<n) (hy : y<n) :
      (x,y)∈footprint q ↔ frame n s t (x,y)∈footprint (orientSlot s t q) := by
    have bx := q.1.isLt
    have by' := q.2.1.isLt
    have ba := q.2.2.1.isLt
    have bb := q.2.2.2.isLt
    have eq := PentominoRectangularSector.reflected (n:=n) (i:=q.1.val) (j:=q.2.1.val)
      (a:=q.2.2.1.val) (b:=q.2.2.2.val) (by omega) (by omega) (by omega) (by omega) hx hy s t
    simpa [footprint,frame,orientSlot,coordinate,PentominoRectangularSector.cell,hx,hy] using eq
  constructor
  · intro hp
    obtain ⟨hx,hy⟩ := footprint_in_board hp
    exact (onGrid hx hy).mp hp
  · intro hp
    obtain ⟨hx,hy⟩ := footprint_in_board hp
    exact (onGrid ((coord_board n s x).mp hx) ((coord_board n t y).mp hy)).mpr hp

theorem framed_packing {n : Nat} (s t : Bool) {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) :
    IsPacking n (mapPacking (frame n s t) F) :=
  packing_involution pack _ (frame_inv n s t) _ (frame_membership s t)

theorem framed_defect {n : Nat} (s t : Bool) (F : Finset (Finset (Nat × Nat))) (p : Nat × Nat) :
    defect (n:=n) (mapPacking (frame n s t) F) p ↔ defect (n:=n) F (frame n s t p) := by
  have eq := mapped_defect (frame n s t) (frame_inv n s t).injective F (frame n s t p)
    (by simp [Finset.mem_product,frame,coord_board])
  simpa only [frame_inv n s t p] using eq

end PentominoPhysical
#print axioms PentominoPhysical.frame_membership
#print axioms PentominoPhysical.framed_packing
#print axioms PentominoPhysical.framed_defect
