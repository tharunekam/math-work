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
  exact (upper_witness ..).mpr ⟨i,j,a,b,by omega,jcol,ha,hb,chosen,cell⟩

theorem band_witness {F : Family} (valid : IsPacking 33 F) (lo hi : Nat) (p : Cell) :
    p∈bandCover F lo hi ↔ ∃ i j a b : Nat, lo≤i ∧ i<hi ∧ j<31 ∧ a≤1 ∧ b≤1 ∧
      vCells i j a b∈F ∧ p∈vCells i j a b := by
  constructor
  · intro member
    obtain ⟨high,old⟩ := Finset.mem_sdiff.mp member
    obtain ⟨i,j,a,b,up,col,ha,hb,chosen,pt⟩ := (upper_witness ..).mp high
    have lower : lo≤i := by
      by_contra! tooEarly
      exact old ((upper_witness ..).mpr ⟨i,j,a,b,tooEarly,col,ha,hb,chosen,pt⟩)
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
  have old : (r,c)∈upperCovered F lo → (r,c)∈upperCovered F hi :=
    fun hit => upper_mono F (by omega) hit
  rw [whole,mem_actualMask,bandCover,Finset.mem_sdiff]
  tauto

/-- At cuts separated by at least two rows the new open overhang comes
entirely from this extension. The inherited and newly placed tile sets
are still disjoint throughout the larger board. -/
theorem staged_spill (F : Family) {lo hi r c : Nat} (gap : lo+2≤hi) :
    r∈actualMask F hi c ↔ hi≤r ∧ (r,c)∈bandCover F lo hi := by
  rw [mem_actualMask,bandCover,Finset.mem_sdiff]
  constructor
  · rintro ⟨recent,over⟩
    refine ⟨over,recent,?_⟩
    intro old
    have bound := overhang_bound old
    omega
  · rintro ⟨over,recent,_⟩
    exact ⟨recent,over⟩

def prefixHoles (F : Family) (h : Nat) : Tile := (holes 33 F).filter (fun p => p.1<h)
def bandHoles (F : Family) (lo hi : Nat) : Tile := (holes 33 F).filter (fun p => lo≤p.1 ∧ p.1<hi)

theorem prefix_card (F : Family) {lo hi : Nat} (le : lo≤hi) :
    (prefixHoles F lo).card+(bandHoles F lo hi).card=(prefixHoles F hi).card := by
  have disj : Disjoint (prefixHoles F lo) (bandHoles F lo hi) := by
    apply Finset.disjoint_left.mpr
    intro p old new
    have a := (Finset.mem_filter.mp old).2
    have b := (Finset.mem_filter.mp new).2.1
    omega
  have eq : prefixHoles F lo ∪ bandHoles F lo hi = prefixHoles F hi := by
    ext p
    simp only [prefixHoles,bandHoles,Finset.mem_union,Finset.mem_filter]
    grind
  rw [←Finset.card_union_of_disjoint disj,eq]

theorem staged_cost (F : Family) :
    (prefixHoles F 9).card+(bandHoles F 9 11).card+(bandHoles F 11 16).card=(prefixHoles F 16).card := by
  rw [prefix_card F (show 9≤11 by decide),prefix_card F (show 11≤16 by decide)]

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
   registered_interface_in_transfer valid 16,fun _ _ low high => staged_cell valid low high,
   fun _ _ low high => staged_cell valid low high,fun _ _ => staged_spill F (by decide),
   fun _ _ => staged_spill F (by decide)⟩

end CapDP.UpperChart
