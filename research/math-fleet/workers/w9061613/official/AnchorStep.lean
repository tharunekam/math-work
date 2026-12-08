import AnchoredMasks
import RowScan

namespace PentominoPhysical

open PentominoSector18.Geometry (OnV mem_official)
open PentominoRowScan (Orientation Band tile)

/-- Horizontal arm of the first tile crossed with the vertical arm of
the second. Both arms are present regardless of the chosen orientations. -/
theorem common_anchor_cell {n : Nat} (q r : Slot n)
    (row : q.1.val=r.1.val) (col : q.2.1.val=r.2.1.val) :
    ∃ p, p∈footprint q ∧ p∈footprint r := by
  refine ⟨(q.1.val+2*q.2.2.1.val,r.2.1.val+2*r.2.2.2.val),?_,?_⟩
  · apply mem_official.mpr
    left
    have hb := r.2.2.2.isLt
    exact ⟨rfl,by omega,by omega⟩
  · apply mem_official.mpr
    right
    have ha := q.2.2.1.isLt
    exact ⟨rfl,by omega,by omega⟩

theorem unique_per_anchor {n : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    {q r : Slot n} (hq : active q) (hr : active r)
    (row : q.1.val=r.1.val) (col : q.2.1.val=r.2.1.val) : q=r := by
  obtain ⟨p,hp,hp'⟩ := common_anchor_cell q r row col
  exact unique p q r hq hr hp hp'

def orientation {n : Nat} (q : Slot n) : Orientation :=
  (decide (q.2.2.1.val=1),decide (q.2.2.2.val=1))

theorem shape_of_slot {n : Nat} (q : Slot n) :
    tile q.2.1.val (orientation q) =
      (⟨rowOfSlot q 0,rowOfSlot q 1,rowOfSlot q 2⟩ : Band) := by
  have ha := q.2.2.1.isLt
  have hb := q.2.2.2.isLt
  have ea : q.2.2.1.val=0 ∨ q.2.2.1.val=1 := by omega
  have eb : q.2.2.2.val=0 ∨ q.2.2.2.val=1 := by omega
  rcases ea with ha'|ha' <;> rcases eb with hb'|hb' <;>
    simp [tile,orientation,rowOfSlot,tileRow,threeBits,PentominoRowScan.bitIndex,ha',hb']

/-- All tiles visible after processing transverse anchors strictly below j. -/
def partialCover {n : Nat} (active : Slot n → Prop) (d k j : Nat)
    (p : Nat × Nat) : Prop := earlier active d k p ∨ anchored active j k p

def startsAt {n : Nat} (active : Slot n → Prop) (k j : Nat) (q : Slot n) : Prop :=
  active q ∧ q.1.val=k ∧ q.2.1.val=j

theorem advance_empty {n d k j : Nat} {active : Slot n → Prop}
    (empty : ¬∃ q, startsAt active k j q) (p : Nat × Nat) :
    partialCover active d k (j+1) p ↔ partialCover active d k j p := by
  unfold partialCover
  constructor
  · rintro (old|⟨q,ha,hk,hj,hp⟩)
    · exact Or.inl old
    · have ne : q.2.1.val≠j := fun h => empty ⟨q,ha,hk,h⟩
      exact Or.inr ⟨q,ha,hk,by omega,hp⟩
  · rintro (old|⟨q,ha,hk,hj,hp⟩)
    · exact Or.inl old
    · exact Or.inr ⟨q,ha,hk,by omega,hp⟩

theorem advance_tile {n d k j : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    {q : Slot n} (pick : startsAt active k j q) (p : Nat × Nat) :
    partialCover active d k (j+1) p ↔ partialCover active d k j p ∨ p∈footprint q := by
  rcases pick with ⟨hq,qr,qc⟩
  constructor
  · rintro (old|⟨t,ht,tk,tj,pt⟩)
    · exact Or.inl (Or.inl old)
    · by_cases prev : t.2.1.val<j
      · exact Or.inl (Or.inr ⟨t,ht,tk,prev,pt⟩)
      · have same := unique_per_anchor unique ht hq (by omega) (by omega)
        exact Or.inr (same ▸ pt)
  · rintro ((old|⟨t,ht,tk,tj,pt⟩)|pq)
    · exact Or.inl old
    · exact Or.inr ⟨t,ht,tk,by omega,pt⟩
    · exact Or.inr ⟨q,hq,qr,by omega,pq⟩

theorem old_apart_tile {n d k j : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    {q : Slot n} (pick : startsAt active k j q)
    {p : Nat × Nat} (old : partialCover active d k j p) : p∉footprint q := by
  rcases pick with ⟨hq,qr,qc⟩
  intro pq
  rcases old with ⟨t,ht,tk,_,pt⟩|⟨t,ht,_,tj,pt⟩ <;>
    have same := unique p t q ht hq pt pq <;> subst t <;> omega

/-- No unprocessed anchor lies weakly to the right of j and still reaches j,
apart from the anchor at j itself. In particular each actual non-hole is
already covered at the instant the single-column scan tests it. -/
theorem current_available {n d k j : Nat} {active : Slot n → Prop}
    (covered : (earlier active d k (k,j) ∨ anchored active d k (k,j))) :
    partialCover active d k (j+1) (k,j) := by
  rcases covered with h|⟨q,ha,hk,_,hp⟩
  · exact Or.inl h
  · have hb := (column_bounds hp).1
    change q.2.1.val≤j at hb
    exact Or.inr ⟨q,ha,hk,by omega,hp⟩

end PentominoPhysical

#print axioms PentominoPhysical.unique_per_anchor
#print axioms PentominoPhysical.shape_of_slot
#print axioms PentominoPhysical.advance_tile
#print axioms PentominoPhysical.old_apart_tile
#print axioms PentominoPhysical.current_available
