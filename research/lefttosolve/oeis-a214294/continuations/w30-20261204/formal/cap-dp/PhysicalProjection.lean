import Compact33
import GeometryTransfer

/-! Projection of a registered physical packing to the exhaustive column group enumerator. -/
namespace CapDP.PhysicalProjection
open CapDP.GeometryTransfer
open OMA.S_oeis_a214294
open Packing33Pilot

abbrev ColumnGroup := CapDP.GeometryTransfer.Group

def bitValue (b : Bool) : Nat := if b then 1 else 0

theorem bit_le (b : Bool) : bitValue b ≤ 1 := by cases b <;> decide

def stamp (j : Nat) (g : ColumnGroup) : Tile :=
  (Finset.range 3).biUnion fun d => (lane g d).image (fun r => (r,j+d))

theorem mem_stamp (j : Nat) (g : ColumnGroup) (r c : Nat) :
    (r,c) ∈ stamp j g ↔ ∃ d < 3, c = j+d ∧ r ∈ lane g d := by
  constructor
  · intro h
    obtain ⟨d,hd,hr⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hr
    have hir : i = r := congrArg Prod.fst he
    have hjc : j+d = c := congrArg Prod.snd he
    exact ⟨d,Finset.mem_range.mp hd,hjc.symm,hir ▸ hi⟩
  · rintro ⟨d,hd,rfl,hr⟩
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr hd,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩

theorem mem_stamp_lane (j : Nat) (g : ColumnGroup) (r d : Nat) (hd : d < 3) :
    (r,j+d) ∈ stamp j g ↔ r ∈ lane g d := by
  rw [mem_stamp]
  constructor
  · rintro ⟨q,_,e,h⟩
    have eq : q = d := by omega
    simpa only [eq] using h
  · intro hr
    exact ⟨d,hd,rfl,hr⟩

theorem stamp_tile (j r : Nat) (b q : Bool) :
    stamp j (tile r b q) = vCells r j (bitValue b) (bitValue q) := by
  ext p
  rcases p with ⟨y,c⟩
  rw [mem_stamp, Packing33Pilot.mem_shape (bit_le b) (bit_le q)]
  constructor
  · rintro ⟨d,hd,rfl,hy⟩
    have h := (mem_tile_lane r b q d y hd).mp hy
    cases b <;> cases q <;> simp [bitValue] at * <;> omega
  · rintro ⟨hr,he,hj,hc,harm⟩
    have hd : c-j < 3 := by omega
    refine ⟨c-j,hd,by omega,(mem_tile_lane r b q (c-j) y hd).mpr ⟨hr,he,?_⟩⟩
    cases b <;> cases q <;> simp [bitValue] at * <;> omega

theorem stamp_empty (j : Nat) : stamp j emptyGroup = ∅ := by
  ext p
  rcases p with ⟨r,c⟩
  simp only [mem_stamp, Finset.notMem_empty, iff_false]
  rintro ⟨d,hd,_,h⟩
  interval_cases d <;> simp [lane,emptyGroup] at h

theorem stamp_combine (j : Nat) (x y : ColumnGroup) :
    stamp j (combine x y) = stamp j x ∪ stamp j y := by
  ext p
  rcases p with ⟨r,c⟩
  rw [Finset.mem_union, mem_stamp, mem_stamp, mem_stamp]
  constructor
  · rintro ⟨d,hd,hc,hit⟩
    have h : r ∈ lane x d ∨ r ∈ lane y d := by
      interval_cases d <;> simpa [lane,combine] using hit
    rcases h with a | b
    · exact Or.inl ⟨d,hd,hc,a⟩
    · exact Or.inr ⟨d,hd,hc,b⟩
  · rintro (⟨d,hd,hc,hit⟩ | ⟨d,hd,hc,hit⟩)
    · refine ⟨d,hd,hc,?_⟩
      interval_cases d <;> simp [lane,combine] at * <;> tauto
    · refine ⟨d,hd,hc,?_⟩
      interval_cases d <;> simp [lane,combine] at * <;> tauto

theorem compatible_of_stamps (j : Nat) (a b : ColumnGroup) (h : Disjoint (stamp j a) (stamp j b)) :
    Compatible a b := by
  have atLane (d : Nat) (hd : d < 3) : Disjoint (lane a d) (lane b d) := by
    apply Finset.disjoint_left.mpr
    intro r ar br
    exact Finset.disjoint_left.mp h ((mem_stamp_lane j a r d hd).mpr ar)
      ((mem_stamp_lane j b r d hd).mpr br)
  exact ⟨by simpa [lane] using atLane 0 (by decide),
         by simpa [lane] using atLane 1 (by decide),
         by simpa [lane] using atLane 2 (by decide)⟩

/-- Every physical tile in the family whose normalized footprint occurs
in this candidate list contributes all of its cells. Repetitions are harmless. -/
def poolCover (F : Family) (j : Nat) : List ColumnGroup → Tile
  | [] => ∅
  | t :: ts =>
    if stamp j t ∈ F then stamp j t ∪ poolCover F j ts else poolCover F j ts

theorem mem_poolCover (F : Family) (j : Nat) (pool : List ColumnGroup) (p : Cell) :
    p ∈ poolCover F j pool ↔ ∃ t ∈ pool, stamp j t ∈ F ∧ p ∈ stamp j t := by
  induction pool with
  | nil => simp [poolCover]
  | cons t ts ih =>
    by_cases ht : stamp j t ∈ F
    · simp only [poolCover, if_pos ht, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨s,hs,hF,hp⟩)
        · exact ⟨t,Or.inl rfl,ht,hp⟩
        · exact ⟨s,Or.inr hs,hF,hp⟩
      · rintro ⟨s,rfl | hs,hF,hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨s,hs,hF,hp⟩
    · simp only [poolCover, if_neg ht, ih, List.mem_cons]
      constructor
      · rintro ⟨s,hs,hF,hp⟩
        exact ⟨s,Or.inr hs,hF,hp⟩
      · rintro ⟨s,rfl | hs,hF,hp⟩
        · exact (ht hF).elim
        · exact ⟨s,hs,hF,hp⟩

theorem actual_selection {F : Family} (valid : IsPacking 33 F) (j : Nat) (pool : List ColumnGroup) :
    ∃ chosen, Selection pool chosen ∧ stamp j (footprint chosen) = poolCover F j pool := by
  induction pool with
  | nil => exact ⟨[],Selection.nil,stamp_empty j⟩
  | cons t ts ih =>
    obtain ⟨chosen,pick,eq⟩ := ih
    by_cases ht : stamp j t ∈ F
    · by_cases old : ∃ s ∈ ts, stamp j s = stamp j t
      · obtain ⟨s,hs,se⟩ := old
        have inc : stamp j t ⊆ poolCover F j ts := by
          intro p hp
          exact (mem_poolCover ..).mpr ⟨s,hs,se.symm ▸ ht,se.symm ▸ hp⟩
        refine ⟨chosen,Selection.skip t pick,?_⟩
        rw [eq,poolCover,if_pos ht]
        exact (sup_eq_right.mpr inc).symm
      · have clear : Disjoint (stamp j t) (stamp j (footprint chosen)) := by
          rw [eq]
          apply Finset.disjoint_left.mpr
          intro p pt pc
          obtain ⟨s,hs,sF,ps⟩ := (mem_poolCover ..).mp pc
          have ne : stamp j t ≠ stamp j s := fun e => old ⟨s,hs,e.symm⟩
          exact Finset.disjoint_left.mp (valid.2 ht sF ne) pt ps
        refine ⟨t::chosen, Selection.take t pick (compatible_of_stamps j _ _ clear), ?_⟩
        rw [footprint,stamp_combine,eq,poolCover,if_pos ht]
    · exact ⟨chosen,Selection.skip t pick,by simpa only [poolCover,if_neg ht] using eq⟩

def columnCover (F : Family) (k j : Nat) : Tile := poolCover F j (columnTiles 33 k j)

theorem column_witness {F : Family} (valid : IsPacking 33 F) (k j : Nat) :
    ∃ chosen, Selection (columnTiles 33 k j) chosen ∧
      stamp j (footprint chosen) = columnCover F k j := actual_selection valid j _

theorem legal_origin {k j : Nat} {g : ColumnGroup} (h : g ∈ columnTiles 33 k j) :
    ∃ r < k, ∃ b q : Bool, g = tile r b q := by
  by_cases fit : j+3 ≤ 33
  · apply (mem_tilesAt_iff ..).mp
    simpa only [columnTiles,if_pos fit] using h
  · simp [columnTiles,fit] at h

theorem distinct_columns {F : Family} (valid : IsPacking 33 F) {k i j : Nat} (ne : i ≠ j) :
    Disjoint (columnCover F k i) (columnCover F k j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨s,hs,sF,ps⟩ := (mem_poolCover ..).mp hi
  obtain ⟨t,ht,tF,pt⟩ := (mem_poolCover ..).mp hj
  obtain ⟨r,_,b,q,rfl⟩ := legal_origin hs
  obtain ⟨u,_,a,d,rfl⟩ := legal_origin ht
  have diff : stamp i (tile r b q) ≠ stamp j (tile u a d) := by
    intro eq
    rw [stamp_tile,stamp_tile] at eq
    exact ne (Packing33Pilot.anchor_orient_injective (bit_le b) (bit_le q) (bit_le a) (bit_le d) eq).2.1
  exact Finset.disjoint_left.mp (valid.2 sF tF diff) ps pt

/-- Every occupied cap-core cell lies in a legal anchor group whose box
actually meets that column. A witness may use both rows of overhang. -/
theorem covered_core_iff {F : Family} (valid : IsPacking 33 F) {k r c : Nat} (hr : r < k) :
    (r,c) ∈ Packing33Pilot.covered F ↔
    ∃ j, j ≤ c ∧ c < j+3 ∧ (r,c) ∈ columnCover F k j := by
  constructor
  · intro hp
    obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,j,a,b,_,hj,ha,hb,rfl⟩ := valid.1 s hs
    have bounds := (Packing33Pilot.mem_shape ha hb).mp ps
    have hi : i < k := by omega
    refine ⟨j,bounds.2.2.1,bounds.2.2.2.1,?_⟩
    let bottom := decide (a = 1)
    let right := decide (b = 1)
    have bit_of_nat (n : Nat) (bound : n ≤ 1) : bitValue (decide (n=1)) = n := by
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> decide
    have ae : bitValue bottom = a := bit_of_nat a ha
    have be : bitValue right = b := bit_of_nat b hb
    have eq : stamp j (tile i bottom right) = vCells i j a b := by rw [stamp_tile,ae,be]
    exact (mem_poolCover ..).mpr ⟨_,legal_tile_in_column k 33 i j bottom right hi hj,
      eq.symm ▸ hs, eq.symm ▸ ps⟩
  · rintro ⟨j,_,_,hp⟩
    obtain ⟨g,_,hF,hp⟩ := (mem_poolCover ..).mp hp
    exact Finset.mem_biUnion.mpr ⟨stamp j g,hF,hp⟩

noncomputable def chosen {F : Family} (valid : IsPacking 33 F) (k j : Nat) : List ColumnGroup :=
  Classical.choose (column_witness valid k j)

noncomputable def actualGroup {F : Family} (valid : IsPacking 33 F) (k j : Nat) : ColumnGroup :=
  footprint (chosen valid k j)

theorem chosen_selection {F : Family} (valid : IsPacking 33 F) (k j : Nat) :
    Selection (columnTiles 33 k j) (chosen valid k j) :=
  (Classical.choose_spec (column_witness valid k j)).1

theorem actualGroup_stamp {F : Family} (valid : IsPacking 33 F) (k j : Nat) :
    stamp j (actualGroup valid k j) = columnCover F k j :=
  (Classical.choose_spec (column_witness valid k j)).2

/-- `age` is the distance from the current column to the earlier anchor.
At the left boundary an anchor before column zero contributes no cells. -/
noncomputable def aged {F : Family} (valid : IsPacking 33 F) (k c age : Nat) : ColumnGroup :=
  if age ≤ c then actualGroup valid k (c-age) else emptyGroup

theorem aged_hit {F : Family} (valid : IsPacking 33 F) (k c age off r : Nat) (hd : age+off < 3) :
    r ∈ lane (aged valid k c age) (age+off) ↔
      age ≤ c ∧ (r,c+off) ∈ columnCover F k (c-age) := by
  by_cases h : age ≤ c
  · have eq : c-age+(age+off) = c+off := by omega
    rw [aged,if_pos h,and_iff_right h,← actualGroup_stamp valid,← mem_stamp_lane (c-age) _ r (age+off) hd,eq]
  · simp [aged,h,lane,emptyGroup]

theorem disjoint_ages {F : Family} (valid : IsPacking 33 F) (k c a b off : Nat)
    (ne : a ≠ b) (ha : a+off < 3) (hb : b+off < 3) :
    Disjoint (lane (aged valid k c a) (a+off)) (lane (aged valid k c b) (b+off)) := by
  apply Finset.disjoint_left.mpr
  intro r h₁ h₂
  obtain ⟨le₁,m₁⟩ := (aged_hit valid k c a off r ha).mp h₁
  obtain ⟨le₂,m₂⟩ := (aged_hit valid k c b off r hb).mp h₂
  have different : c-a ≠ c-b := by omega
  exact Finset.disjoint_left.mp (distinct_columns valid different) m₁ m₂

theorem core_ages {F : Family} (valid : IsPacking 33 F) (k c r : Nat) (hr : r < k) :
    (r,c) ∈ Packing33Pilot.covered F ↔
      r ∈ (aged valid k c 2).last ∨ r ∈ (aged valid k c 1).middle ∨
      r ∈ (aged valid k c 0).first := by
  have a := aged_hit valid k c 2 0 r (by decide)
  have b := aged_hit valid k c 1 0 r (by decide)
  have d := aged_hit valid k c 0 0 r (by decide)
  simp [lane] at a b d
  rw [covered_core_iff valid hr]
  constructor
  · rintro ⟨j,hj,hright,hit⟩
    rcases (show j+2=c ∨ j+1=c ∨ j=c by omega) with eq | eq | eq
    · apply Or.inl
      apply a.mpr
      exact ⟨by omega, by simpa only [show c-2 = j by omega] using hit⟩
    · apply Or.inr
      apply Or.inl
      apply b.mpr
      exact ⟨by omega, by simpa only [show c-1 = j by omega] using hit⟩
    · exact Or.inr (Or.inr (d.mpr (by simpa only [eq] using hit)))
  · rintro (two | one | zero)
    · obtain ⟨le,hit⟩ := a.mp two
      exact ⟨c-2, by omega, by omega, hit⟩
    · obtain ⟨le,hit⟩ := b.mp one
      exact ⟨c-1, by omega, by omega, hit⟩
    · exact ⟨c,le_rfl,by omega,d.mp zero⟩

def requiredColumn (F : Family) (k c : Nat) : Column :=
  ⟨columnTiles 33 k c, (Finset.range k).filter (fun r => (r,c) ∈ Packing33Pilot.covered F)⟩

theorem actual_fit {F : Family} (valid : IsPacking 33 F) (k c : Nat) :
    PhysicalFit (Finset.range k) (requiredColumn F k c).required
      (aged valid k c 2) (aged valid k c 1) (actualGroup valid k c) := by
  have z : aged valid k c 0 = actualGroup valid k c := by simp [aged]
  rw [←z]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [lane] using disjoint_ages valid k c 2 0 0 (by decide) (by decide) (by decide)
  · simpa [lane] using disjoint_ages valid k c 1 0 0 (by decide) (by decide) (by decide)
  · simpa [lane] using disjoint_ages valid k c 1 0 1 (by decide) (by decide) (by decide)
  · ext r
    simp only [requiredColumn,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hit,hr⟩
      refine ⟨hr,(core_ages valid k c r hr).mpr ?_⟩
      tauto
    · rintro ⟨hr,hit⟩
      have covered := (core_ages valid k c r hr).mp hit
      tauto

def columns (F : Family) (k : Nat) : Nat → Nat → List Column
  | 0, _ => []
  | n+1, c => requiredColumn F k c :: columns F k n (c+1)

theorem actual_schedule {F : Family} (valid : IsPacking 33 F) (k n c : Nat) :
    ∃ output, Schedule (Finset.range k) (aged valid k c 2) (aged valid k c 1) (columns F k n c)
      (pending (aged valid k (c+n) 2) (aged valid k (c+n) 1)) output := by
  induction n generalizing c with
  | zero => exact ⟨[],Schedule.done _ _⟩
  | succ n ih =>
    obtain ⟨out,rest⟩ := ih (c+1)
    have stepA : aged valid k (c+1) 2 = aged valid k c 1 := by
      by_cases pos : 1 ≤ c
      · simp only [aged,if_pos pos,if_pos (show 2 ≤ c+1 by omega),show c+1-2 = c-1 by omega]
      · simp only [aged,if_neg pos,if_neg (show ¬ 2 ≤ c+1 by omega)]
    have stepB : aged valid k (c+1) 1 = actualGroup valid k c := by simp [aged]
    rw [stepA,stepB,show c+1+n = c+(n+1) by omega] at rest
    exact ⟨_,Schedule.step (chosen_selection valid k c) (actual_fit valid k c) rest⟩

private theorem empty_selection {ss : List ColumnGroup} (h : Selection [] ss) : ss = [] := by
  cases h
  rfl

theorem beyond_edge {F : Family} (valid : IsPacking 33 F) (k j : Nat) (noRoom : ¬ j+3 ≤ 33) :
    actualGroup valid k j = emptyGroup := by
  have hs := chosen_selection valid k j
  rw [columnTiles,if_neg noRoom] at hs
  simp only [actualGroup,empty_selection hs,footprint]

/-- Each registered packing supplies an accepting path for its own exact
cap holes. The output records the occupied overhang rows in column order. -/
theorem registered_packing_in_transfer {F : Family} (valid : IsPacking 33 F) (k : Nat) :
    ∃ output, (pending emptyGroup emptyGroup,output) ∈
      evaluate (Finset.range k) (columns F k 33 0) (pending emptyGroup emptyGroup) := by
  obtain ⟨out,path⟩ := actual_schedule valid k 33 0
  have hl₂ : aged valid k 0 2 = emptyGroup := by simp [aged]
  have hl₁ : aged valid k 0 1 = emptyGroup := by simp [aged]
  have hr₂ : aged valid k 33 2 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 2 ≤ 33)] using beyond_edge valid k 31 (by decide)
  have hr₁ : aged valid k 33 1 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 1 ≤ 33)] using beyond_edge valid k 32 (by decide)
  have endpos : 0+33=33 := rfl
  rw [hl₂,hl₁,endpos,hr₂,hr₁] at path
  exact ⟨out,schedule_mem path⟩

end CapDP.PhysicalProjection
