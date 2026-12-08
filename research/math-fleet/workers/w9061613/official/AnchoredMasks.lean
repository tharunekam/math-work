import SweepMasks
import SectorGeometry

namespace PentominoPhysical
open OMA.S_oeis_a214294
open PentominoSector18.Geometry (OnV mem_official)

def threeBits (j : Nat) : Nat := 2^j ||| 2^(j+1) ||| 2^(j+2)

theorem threeBits_bit (j y : Nat) : (threeBits j).testBit y=true ↔ j≤y ∧ y<j+3 := by
  simp [threeBits,Nat.testBit_two_pow]
  omega

/-- Row at displacement `r` inside a V-pentomino's bounding square. -/
def tileRow (j a b r : Nat) : Nat :=
  if r=2*a then threeBits j else if r<3 then 2^(j+2*b) else 0

theorem tileRow_bit (i j a b r y : Nat) (ha : a≤1) (hb : b≤1) :
    (tileRow j a b r).testBit y=true ↔ (i+r,y)∈vCells i j a b := by
  rw [mem_official]
  unfold OnV
  by_cases broad : r=2*a
  · simp only [tileRow,if_pos broad,threeBits_bit]
    omega
  · by_cases near : r<3
    · simp [tileRow,broad,near,Nat.testBit_two_pow]
      omega
    · simp [tileRow,broad,near]
      omega

def rowOfSlot {n : Nat} (q : Slot n) (r : Nat) : Nat :=
  tileRow q.2.1.val q.2.2.1.val q.2.2.2.val r

theorem rowOfSlot_bit {n : Nat} (q : Slot n) (r y : Nat) :
    (rowOfSlot q r).testBit y=true ↔ (q.1.val+r,y)∈footprint q := by
  apply tileRow_bit <;> omega

noncomputable def selectedAt {n : Nat} (active : Slot n → Prop) (d k : Nat) :
    Finset (Slot n) := by
  classical
  exact Finset.univ.filter (fun q => active q ∧ q.1.val=k ∧ q.2.1.val<d)

theorem selectedAt_iff {n : Nat} (active : Slot n → Prop) (d k : Nat) (q : Slot n) :
    q∈selectedAt active d k ↔ active q ∧ q.1.val=k ∧ q.2.1.val<d := by
  classical
  simp [selectedAt]

def slotUnion {n : Nat} (r : Nat) : List (Slot n) → Nat
  | [] => 0
  | q::qs => rowOfSlot q r ||| slotUnion r qs

theorem slotUnion_bit {n : Nat} (r y : Nat) (qs : List (Slot n)) :
    (slotUnion r qs).testBit y = true ↔ ∃ q∈qs, (q.1.val+r,y)∈footprint q := by
  induction qs with
  | nil => simp [slotUnion]
  | cons q qs ih =>
    rw [slotUnion,Nat.testBit_or,Bool.or_eq_true,rowOfSlot_bit,ih]
    constructor
    · rintro (hp | ⟨z,hz,hp⟩)
      · exact ⟨q,List.mem_cons_self,hp⟩
      · exact ⟨z,List.mem_cons_of_mem q hz,hp⟩
    · rintro ⟨z,hz,hp⟩
      rcases List.mem_cons.mp hz with h|h
      · subst z
        exact Or.inl hp
      · exact Or.inr ⟨z,h,hp⟩

private theorem bool_ext_true (x y : Bool) (h : x=true ↔ y=true) : x=y := by
  cases x <;> cases y <;> simp_all

/-- The physical anchored group is exactly the bitwise union of the selected
local shape rows. In particular an arbitrary packing cannot introduce a
three-column mask lying outside the enumeration of its actual anchors. -/
theorem anchored_mask_eq {n : Nat} (active : Slot n → Prop) (d k r : Nat) :
    rowMask (d+2) (k+r) (anchored active d k) =
    slotUnion r (selectedAt active d k).toList := by
  classical
  apply Nat.eq_of_testBit_eq
  intro y
  apply bool_ext_true
  rw [rowMask_bit,slotUnion_bit]
  constructor
  · rintro ⟨_,q,hq,hk,hd,hp⟩
    refine ⟨q,?_,?_⟩
    · exact Finset.mem_toList.mpr ((selectedAt_iff active d k q).mpr ⟨hq,hk,hd⟩)
    · simpa only [hk] using hp
  · rintro ⟨q,mem,hp⟩
    obtain ⟨hq,hk,hd⟩ := (selectedAt_iff active d k q).mp (Finset.mem_toList.mp mem)
    have bound := (column_bounds hp).2
    change y≤q.2.1.val+2 at bound
    exact ⟨by omega,q,hq,hk,hd,by simpa only [hk] using hp⟩

end PentominoPhysical

#print axioms PentominoPhysical.tileRow_bit
#print axioms PentominoPhysical.slotUnion_bit
#print axioms PentominoPhysical.anchored_mask_eq
