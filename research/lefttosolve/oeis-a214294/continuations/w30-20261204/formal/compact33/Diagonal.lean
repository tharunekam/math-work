import Compact33

/-! The q2552 decomposition keeps every tile meeting either low 17-square.
Any remaining physical V lies wholly in one of the opposite high 16-squares.
Shared low-corner tiles have anchors in the central 3-by-3 grid. -/
namespace Packing33Pilot.Diagonal
open OMA.S_oeis_a214294 Packing33Pilot

def Low (p : Cell) : Prop :=
  (p.1 ≤ 16 ∧ p.2 ≤ 16) ∨ (16 ≤ p.1 ∧ 16 ≤ p.2)
def NE (p : Cell) : Prop := p.1 < 16 ∧ 17 ≤ p.2
def SW (p : Cell) : Prop := 17 ≤ p.1 ∧ p.2 < 16

instance (p : Cell) : Decidable (Low p) := by unfold Low; infer_instance
instance (p : Cell) : Decidable (NE p) := by unfold NE; infer_instance
instance (p : Cell) : Decidable (SW p) := by unfold SW; infer_instance

theorem outside_low (p : Cell) : ¬ Low p ↔ NE p ∨ SW p := by
  dsimp [Low, NE, SW]
  omega

theorem high_disjoint {p : Cell} (ne : NE p) (sw : SW p) : False := by
  dsimp [NE] at ne
  dsimp [SW] at sw
  omega

theorem shape_separated {i j a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (avoid : ∀ p ∈ vCells i j a b, ¬ Low p) :
    (i + 3 ≤ 16 ∧ 17 ≤ j) ∨ (17 ≤ i ∧ j + 3 ≤ 16) := by
  have h0 := avoid (i,j+2*b) ((mem_shape ha hb).mpr (by omega))
  have h2 := avoid (i+2,j+2*b) ((mem_shape ha hb).mpr (by omega))
  have k0 := avoid (i+2*a,j) ((mem_shape ha hb).mpr (by omega))
  have k2 := avoid (i+2*a,j+2) ((mem_shape ha hb).mpr (by omega))
  dsimp only [Low] at h0 h2 k0 k2
  omega

theorem tile_separated {s : Tile} (legal : s ∈ placements 33)
    (avoid : ∀ p ∈ s, ¬ Low p) :
    (∀ p ∈ s, NE p) ∨ (∀ p ∈ s, SW p) := by
  obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := legal
  rcases shape_separated ha hb avoid with hn | hs
  · left
    rintro ⟨r,c⟩ hp
    have bounds := (mem_shape ha hb).mp hp
    dsimp [NE]
    omega
  · right
    rintro ⟨r,c⟩ hp
    have bounds := (mem_shape ha hb).mp hp
    dsimp [SW]
    omega

def lowFamily (F : Family) : Family := F.filter (fun s => ∃ p ∈ s, Low p)
def remainder (F : Family) : Family := F \ lowFamily F
def neFamily (F : Family) : Family := (remainder F).filter (fun s => ∀ p ∈ s, NE p)
def swFamily (F : Family) : Family := (remainder F).filter (fun s => ∀ p ∈ s, SW p)

theorem low_subset (F : Family) : lowFamily F ⊆ F := Finset.filter_subset _ _
theorem remainder_subset (F : Family) : remainder F ⊆ F := Finset.sdiff_subset
theorem ne_subset (F : Family) : neFamily F ⊆ F :=
  (Finset.filter_subset _ _).trans (remainder_subset F)
theorem sw_subset (F : Family) : swFamily F ⊆ F :=
  (Finset.filter_subset _ _).trans (remainder_subset F)

theorem remaining_avoids {F : Family} {s : Tile} (member : s ∈ remainder F) :
    ∀ p ∈ s, ¬ Low p := by
  obtain ⟨original,away⟩ := Finset.mem_sdiff.mp member
  intro p hp hlow
  exact away (Finset.mem_filter.mpr ⟨original,p,hp,hlow⟩)

theorem family_split {F : Family} (valid : IsPacking 33 F) :
    F = lowFamily F ∪ neFamily F ∪ swFamily F := by
  ext s
  simp only [Finset.mem_union]
  constructor
  · intro member
    by_cases hlow : s ∈ lowFamily F
    · exact Or.inl (Or.inl hlow)
    · have rest : s ∈ remainder F := Finset.mem_sdiff.mpr ⟨member,hlow⟩
      rcases tile_separated (valid.1 s member) (remaining_avoids rest) with ne | sw
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨rest,ne⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨rest,sw⟩)
  · rintro ((hlow | hn) | hs)
    · exact low_subset F hlow
    · exact ne_subset F hn
    · exact sw_subset F hs

theorem low_packing {F : Family} (valid : IsPacking 33 F) :
    IsPacking 33 (lowFamily F) := packing_subset valid (low_subset F)
theorem ne_packing {F : Family} (valid : IsPacking 33 F) :
    IsPacking 33 (neFamily F) := packing_subset valid (ne_subset F)
theorem sw_packing {F : Family} (valid : IsPacking 33 F) :
    IsPacking 33 (swFamily F) := packing_subset valid (sw_subset F)

theorem low_coverage {F : Family} {p : Cell} (low : Low p) :
    p ∈ covered (lowFamily F) ↔ p ∈ covered F := by
  constructor
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨s,low_subset F member,cell⟩
  · intro hit
    obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨member,p,cell,low⟩,cell⟩

theorem low_holes {F : Family} {p : Cell} (low : Low p) :
    p ∈ holes 33 (lowFamily F) ↔ p ∈ holes 33 F := by
  simp only [holes,Finset.mem_sdiff,low_coverage low]

theorem covered_split {F : Family} (valid : IsPacking 33 F) :
    covered F = covered (lowFamily F) ∪ covered (neFamily F) ∪ covered (swFamily F) := by
  have split := family_split valid
  ext p
  simp only [covered,Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨s,member,cell⟩
    rw [split] at member
    rcases Finset.mem_union.mp member with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inl (Or.inl ⟨s,h,cell⟩)
      · exact Or.inl (Or.inr ⟨s,h,cell⟩)
    · exact Or.inr ⟨s,h,cell⟩
  · rintro ((⟨s,member,cell⟩ | ⟨s,member,cell⟩) | ⟨s,member,cell⟩)
    · exact ⟨s,low_subset F member,cell⟩
    · exact ⟨s,ne_subset F member,cell⟩
    · exact ⟨s,sw_subset F member,cell⟩

theorem ne_covered {F : Family} {p : Cell} (hit : p ∈ covered (neFamily F)) : NE p := by
  obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
  exact (Finset.mem_filter.mp member).2 p cell

theorem sw_covered {F : Family} {p : Cell} (hit : p ∈ covered (swFamily F)) : SW p := by
  obtain ⟨s,member,cell⟩ := Finset.mem_biUnion.mp hit
  exact (Finset.mem_filter.mp member).2 p cell

theorem ne_holes {F : Family} (valid : IsPacking 33 F) {p : Cell} (high : NE p)
    (inside : p ∈ board 33) :
    p ∈ holes 33 F ↔ p ∉ covered (lowFamily F) ∧ p ∉ covered (neFamily F) := by
  have absent : p ∉ covered (swFamily F) := fun h => high_disjoint high (sw_covered h)
  simp only [holes,Finset.mem_sdiff,inside,true_and,covered_split valid,Finset.mem_union,
    not_or,absent,not_false_eq_true,and_true]

theorem sw_holes {F : Family} (valid : IsPacking 33 F) {p : Cell} (high : SW p)
    (inside : p ∈ board 33) :
    p ∈ holes 33 F ↔ p ∉ covered (lowFamily F) ∧ p ∉ covered (swFamily F) := by
  have absent : p ∉ covered (neFamily F) := fun h => high_disjoint (ne_covered h) high
  simp only [holes,Finset.mem_sdiff,inside,true_and,covered_split valid,Finset.mem_union,
    not_or,absent,not_false_eq_true,and_true]

theorem shared_anchors {i j a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (nw : ∃ p ∈ vCells i j a b, p.1 ≤ 16 ∧ p.2 ≤ 16)
    (se : ∃ p ∈ vCells i j a b, 16 ≤ p.1 ∧ 16 ≤ p.2) :
    14 ≤ i ∧ i ≤ 16 ∧ 14 ≤ j ∧ j ≤ 16 := by
  obtain ⟨⟨r,c⟩,ncell,nrow,ncol⟩ := nw
  obtain ⟨⟨u,v⟩,scell,srow,scol⟩ := se
  have nb := (mem_shape ha hb).mp ncell
  have sb := (mem_shape ha hb).mp scell
  dsimp at nrow ncol srow scol
  omega

end Packing33Pilot.Diagonal
