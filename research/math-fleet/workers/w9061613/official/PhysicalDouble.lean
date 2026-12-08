import DoubleShapes
import DoubleAll
import OrdinaryEdge
namespace PentominoDoublePhysical

open OMA.S_oeis_a214294
open PentominoPhysical
open PentominoDirectDouble
open PentominoSector18.Geometry (OnV mem_official)

theorem physical_bit {n : Nat} (q : Slot n) (p : Nat) (i : q.1.val<15) (j : q.2.1.val<15) :
    (tileMask q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val).testBit p=true ↔
      (p/17,p%17)∈footprint q := by
  have a := q.2.2.1.isLt
  have b := q.2.2.2.isLt
  change _ ↔ (p/17,p%17)∈vCells _ _ _ _
  rw [tilesAt_test,mem_official]
  simp [tilesAt,OnV] <;> omega

def selectedMask {n : Nat} (active : Slot n → Prop) (m : Nat) : Prop :=
  ∃ q, active q ∧ q.1.val<15 ∧ q.2.1.val<15 ∧
    m=tileMask q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val

theorem mask_disjoint {n : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r) :
    ∀ a b, selectedMask active a → selectedMask active b → a≠b →
      ∀ j, a.testBit j=true → b.testBit j=false := by
  rintro _ _ ⟨q,hq,qi,qj,rfl⟩ ⟨r,hr,ri,rj,rfl⟩ different z bit
  cases h : (tileMask r.1.val r.2.1.val r.2.2.1.val r.2.2.2.val).testBit z with
  | false => rfl
  | true =>
    have same := unique (z/17,z%17) q r hq hr
      ((physical_bit q z qi qj).mp bit) ((physical_bit r z ri rj).mp h)
    subst r
    exact False.elim (different rfl)

theorem corner_pair_ordinary {n a b : Nat} (large : 15≤n) (av : a<81) (bv : b<81)
    (ordered : a<b) {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (exactH : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔
      ((x,y)=(a/9,a%9) ∨ (x,y)=(b/9,b%9))) : ordinary a b=true := by
  classical
  obtain ⟨active,occupancy,unique⟩ := physical_assignment pack
  let selected := selectedMask active
  have marked_iff (p : Nat) (req : core p=true) :
      (marked a b).testBit p=true ↔ defect (n:=n) F (p/17,p%17) := by
    have inside : p/17<15 ∧ p%17<15 := by simpa [core] using req
    rw [marked_bit,exactH _ inside.1 _ inside.2]
    simp only [Prod.mk.injEq]
    unfold point
    omega
  have covers : ∀ p, core p=true → (marked a b).testBit p=false →
      ∃ m∈ways p, selected m ∧ m.testBit p=true := by
    intro p required empty
    have inside : p/17<15 ∧ p%17<15 := by simpa [core] using required
    have nonhole : ¬defect (n:=n) F (p/17,p%17) := by
      intro hole
      have bad := (marked_iff p required).mpr hole
      simp [empty] at bad
    have existsQ : ∃ q, active q ∧ (p/17,p%17)∈footprint q :=
      Classical.not_not.mp (fun h => nonhole ((defect_iff occupancy (by dsimp; omega) (by dsimp; omega)).mpr h))
    obtain ⟨q,hq,hp⟩ := existsQ
    have row := (row_bounds hp).1
    have col := (column_bounds hp).1
    change q.1.val≤p/17 at row
    change q.2.1.val≤p%17 at col
    have qi : q.1.val<15 := by omega
    have qj : q.2.1.val<15 := by omega
    have bit := (physical_bit q p qi qj).mpr hp
    exact ⟨_,mask_in_ways qi qj q.2.2.1.isLt q.2.2.2.isLt required bit,⟨q,hq,qi,qj,rfl⟩,bit⟩
  have initial : PentominoSector18.Search.Consistent selected (marked a b) := by
    rintro _ ⟨q,hq,qi,qj,rfl⟩
    left
    intro p tile
    cases h : (marked a b).testBit p with
    | false => rfl
    | true =>
      have pair := (marked_bit a b p).mp h
      have required : core p=true := by
        rcases pair with e|e <;> subst p <;> simp [core,point] <;> omega
      have unused := (marked_iff p required).mp h
      have tileContains := (physical_bit q p qi qj).mp tile
      have onBoard := footprint_in_board tileContains
      exact False.elim (((defect_iff occupancy onBoard.1 onBoard.2).mp unused) ⟨q,hq,tileContains⟩)
  cases good : ordinary a b with
  | true => rfl
  | false =>
    exact False.elim (PentominoCornerSearch.check_sound core ways node (marked a b) selected covers
      (mask_disjoint unique) 44 (root a b) (marked a b) (fun _ h => h) initial
      (table_reject av bv ordered good))

end PentominoDoublePhysical
#print axioms PentominoDoublePhysical.physical_bit
#print axioms PentominoDoublePhysical.mask_disjoint
#print axioms PentominoDoublePhysical.corner_pair_ordinary
