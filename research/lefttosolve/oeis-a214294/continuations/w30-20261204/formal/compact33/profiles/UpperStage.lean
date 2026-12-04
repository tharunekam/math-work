import UpperSpill

set_option maxHeartbeats 150000


/-! Physical consistency of the nine-row cap followed by two and five extra rows. -/
namespace CapDP.UpperChart
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection

def bandCover (F : Family) (lo hi : Nat) : Tile := upperCovered F hi \ upperCovered F lo

theorem upper_mono (F : Family) {lo hi : Nat} (le : lo≤hi) : upperCovered F lo ⊆ upperCovered F hi := by
  intro p used
  obtain ⟨i,j,a,b,irow,jcol,ha,hb,chosen,cell⟩ := (upper_witness ..).mp used
  exact (upper_witness ..).mpr ⟨i,j,a,b,Nat.lt_of_lt_of_le irow le,jcol,ha,hb,chosen,cell⟩

theorem band_witness {F : Family} (valid : IsPacking 33 F) (lo hi : Nat) (p : Cell) :
    p∈bandCover F lo hi ↔ ∃ i j a b : Nat, lo≤i ∧ i<hi ∧ j<31 ∧ a≤1 ∧ b≤1 ∧
      vCells i j a b∈F ∧ p∈vCells i j a b := by
  constructor
  · intro member
    obtain ⟨high,old⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩ := (upper_witness ..).mp high
    have lower : lo≤i := Nat.le_of_not_lt (fun tooEarly =>
      old ((upper_witness ..).mpr ⟨i,j,a,b,tooEarly,col,ha,hb,chosen,pt⟩))
    exact ⟨i,j,a,b,lower,up,col,ha,hb,chosen,pt⟩
  · rintro ⟨i,j,a,b,lower,up,col,ha,hb,chosen,pt⟩
    refine Finset.mem_sdiff.mpr ⟨(upper_witness ..).mpr ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩,?_⟩
    exact fun prior => Finset.disjoint_left.mp (lower_tile_disjoint valid ha hb lower chosen) pt prior

theorem inherited_disjoint (F : Family) (lo hi : Nat) :
    Disjoint (upperCovered F lo) (bandCover F lo hi) := by
  apply Finset.disjoint_left.mpr
  intro p old recent
  exact (Finset.mem_sdiff.mp recent).2 old

/-- A measured extension cell is occupied exactly by its inherited
overhang or by a tile anchored in the newly admitted rows. -/
theorem staged_cell {F : Family} (valid : IsPacking 33 F) {lo hi r c : Nat}
    (lower : lo≤r) (upper : r<hi) :
    (r,c)∈covered F ↔ r∈actualMask F lo c ∨ (r,c)∈bandCover F lo hi := by
  have whole := (core_ages valid hi c r upper).trans (upper_ages valid hi c r).symm
  constructor
  · intro hit
    have present := whole.mp hit
    by_cases old : (r,c)∈upperCovered F lo
    · exact Or.inl ((mem_actualMask ..).mpr ⟨old,lower⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨present,old⟩)
  · rintro (prior|recent)
    · have le := Nat.le_trans lower (Nat.le_of_lt upper)
      exact whole.mpr (upper_mono F le ((mem_actualMask ..).mp prior).1)
    · exact whole.mpr (Finset.mem_sdiff.mp recent).1

/-- At cuts separated by at least two rows the new open overhang comes
entirely from this extension. The inherited and newly placed tile sets
are still disjoint throughout the larger board. -/
theorem staged_spill (F : Family) {lo hi r c : Nat} (gap : lo+2≤hi) :
    r∈actualMask F hi c ↔ hi≤r ∧ (r,c)∈bandCover F lo hi := by
  constructor
  · intro hit
    obtain ⟨recent,over⟩ := (mem_actualMask ..).mp hit
    exact ⟨over,Finset.mem_sdiff.mpr ⟨recent,fun old =>
      (Nat.not_lt_of_ge (Nat.le_trans gap over)) (overhang_bound old)⟩⟩
  · rintro ⟨over,part⟩
    exact (mem_actualMask ..).mpr ⟨(Finset.mem_sdiff.mp part).1,over⟩

def prefixHoles (F : Family) (h : Nat) : Tile := (holes 33 F).filter (fun p => p.1<h)
def bandHoles (F : Family) (lo hi : Nat) : Tile := (holes 33 F).filter (fun p => lo≤p.1 ∧ p.1<hi)

theorem prefix_card (F : Family) {lo hi : Nat} (le : lo≤hi) :
    (prefixHoles F lo).card+(bandHoles F lo hi).card=(prefixHoles F hi).card := by
  have disj : Disjoint (prefixHoles F lo) (bandHoles F lo hi) := by
    apply Finset.disjoint_left.mpr
    intro p old new
    have a : p.1<lo := (Finset.mem_filter.mp old).2
    have b : lo≤p.1 := (Finset.mem_filter.mp new).2.1
    exact (Nat.not_lt_of_ge b) a
  have eq : prefixHoles F lo ∪ bandHoles F lo hi = prefixHoles F hi := by
    apply Finset.ext
    intro p
    constructor
    · intro hit
      rcases Finset.mem_union.mp hit with first|second
      · obtain ⟨hole,small⟩ := Finset.mem_filter.mp first
        exact Finset.mem_filter.mpr ⟨hole,Nat.lt_of_lt_of_le small le⟩
      · obtain ⟨hole,between⟩ := Finset.mem_filter.mp second
        exact Finset.mem_filter.mpr ⟨hole,between.2⟩
    · intro hit
      obtain ⟨hole,upper⟩ := Finset.mem_filter.mp hit
      by_cases low : p.1<lo
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hole,low⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hole,Nat.le_of_not_lt low,upper⟩)
  exact (Finset.card_union_of_disjoint disj).symm.trans (congrArg Finset.card eq)

theorem staged_cost (F : Family) :
    (prefixHoles F 9).card+(bandHoles F 9 11).card+(bandHoles F 11 16).card=(prefixHoles F 16).card := by
  exact (congrArg (fun n => n+(bandHoles F 11 16).card)
    (prefix_card F (show 9≤11 by decide))).trans (prefix_card F (show 11≤16 by decide))

def LayerRun (F : Family) (h : Nat) : Prop :=
  (pending emptyGroup emptyGroup,maskColumns F h 33 0) ∈
    evaluate (Finset.range h) (columns F h 33 0) (pending emptyGroup emptyGroup)

structure Staged (F : Family) : Prop where
  nine : LayerRun F 9
  eleven : LayerRun F 11
  sixteen : LayerRun F 16
  union9 : ∀ r c, 9≤r → r<11 →
    ((r,c)∈covered F ↔ r∈actualMask F 9 c ∨ (r,c)∈bandCover F 9 11)
  union11 : ∀ r c, 11≤r → r<16 →
    ((r,c)∈covered F ↔ r∈actualMask F 11 c ∨ (r,c)∈bandCover F 11 16)
  spill11 : ∀ r c, r∈actualMask F 11 c ↔ 11≤r ∧ (r,c)∈bandCover F 9 11
  spill16 : ∀ r c, r∈actualMask F 16 c ↔ 16≤r ∧ (r,c)∈bandCover F 11 16

theorem staged_history {F : Family} (valid : IsPacking 33 F) : Staged F :=
  ⟨registered_interface_in_transfer valid 9,registered_interface_in_transfer valid 11,
   registered_interface_in_transfer valid 16,
   fun r c low high => staged_cell (lo:=9) (hi:=11) (r:=r) (c:=c) valid low high,
   fun r c low high => staged_cell (lo:=11) (hi:=16) (r:=r) (c:=c) valid low high,
   fun r c => staged_spill (lo:=9) (hi:=11) (r:=r) (c:=c) F (by decide),
   fun r c => staged_spill (lo:=11) (hi:=16) (r:=r) (c:=c) F (by decide)⟩

end CapDP.UpperChart
