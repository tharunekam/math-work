import PhysicalDouble
namespace PentominoDoublePhysical
open OMA.S_oeis_a214294 PentominoPhysical PentominoDirectDouble

def demand (d p : Nat) : Bool := decide (p/17<d ∧ p%17<d)

/-- A single fixed 17-column encoding handles every open subcorner of depth
at most 15, any fixed hole subset, and every genuine packing outside the
window. Only core points need to be covered; both overhang cells of each
physical shape still participate in every collision test. -/
theorem fixed_profile_refutation {n d used : Nat} (large : 15≤n) (small : d≤15)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (local : ∀ p, demand d p=true → (used.testBit p=true ↔ defect (n:=n) F (p/17,p%17)))
    (inside : ∀ p, used.testBit p=true → demand d p=true)
    (nodes : Nat→PentominoCornerSearch.Node) (fuel start : Nat)
    (check : PentominoCornerSearch.check (demand d) ways nodes fuel start used=true) : False := by
  classical
  obtain ⟨active,occupancy,unique⟩ := physical_assignment pack
  let selected := selectedMask active
  have covers : ∀ p, demand d p=true → used.testBit p=false →
      ∃ m∈ways p, selected m ∧ m.testBit p=true := by
    intro p required empty
    have inCore : p/17<d ∧ p%17<d := by simpa [demand] using required
    have nonhole : ¬defect (n:=n) F (p/17,p%17) := by
      intro hole
      have bad := (local p required).mpr hole
      simp [empty] at bad
    have existsQ : ∃ q, active q ∧ (p/17,p%17)∈footprint q :=
      Classical.not_not.mp (fun neg => nonhole ((defect_iff occupancy (by dsimp; omega) (by dsimp; omega)).mpr neg))
    obtain ⟨q,hq,hp⟩ := existsQ
    have row := (row_bounds hp).1
    have col := (column_bounds hp).1
    change q.1.val≤p/17 at row
    change q.2.1.val≤p%17 at col
    have qi : q.1.val<15 := by omega
    have qj : q.2.1.val<15 := by omega
    have bit := (physical_bit q p qi qj).mpr hp
    have req : core p=true := by simp [core] <;> omega
    exact ⟨_,mask_in_ways qi qj q.2.2.1.isLt q.2.2.2.isLt req bit,⟨q,hq,qi,qj,rfl⟩,bit⟩
  have initial : PentominoSector18.Search.Consistent selected used := by
    rintro _ ⟨q,hq,qi,qj,rfl⟩
    left
    intro p shape
    cases hp : used.testBit p with
    | false => rfl
    | true =>
      have hole := (local p (inside p hp)).mp hp
      have touch := (physical_bit q p qi qj).mp shape
      have board := footprint_in_board touch
      exact False.elim (((defect_iff occupancy board.1 board.2).mp hole) ⟨q,hq,touch⟩)
  exact PentominoCornerSearch.check_sound (demand d) ways nodes used selected covers
    (mask_disjoint unique) fuel start used (fun _ h=>h) initial check

end PentominoDoublePhysical
#print axioms PentominoDoublePhysical.fixed_profile_refutation
