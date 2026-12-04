import PhysicalProjection
import Symmetry
import RowMachine

/-! The row word used by the symbolic checker covers every actual geometric column group. -/
namespace CapDP.RowGeometry
open OMA.S_oeis_a214294 Packing33Pilot CapDP.GeometryTransfer CapDP.PhysicalProjection
open CapDP.RowMachine CapDP.BitTransfer
abbrev G := CapDP.GeometryTransfer.Group

theorem stamp_injective (j : Nat) : Function.Injective (stamp j) := by
  intro a b eq
  have lanes (i : Nat) (hi : i<3) : lane a i = lane b i := by
    ext r
    rw [←mem_stamp_lane j a r i hi,←mem_stamp_lane j b r i hi,eq]
  cases a with
  | mk x y z =>
    cases b with
    | mk u v w =>
      have hx : x = u := lanes 0 (by decide)
      have hy : y = v := lanes 1 (by decide)
      have hz : z = w := lanes 2 (by decide)
      subst u
      subst v
      subst w
      rfl

theorem disjoint_stamps (j : Nat) (a b : G) (h : Compatible a b) :
    Disjoint (stamp j a) (stamp j b) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨r,c⟩ ha hb
  obtain ⟨d,hd,hc,hit⟩ := (mem_stamp ..).mp ha
  obtain ⟨e,_,he,hit'⟩ := (mem_stamp ..).mp hb
  have same : e=d := by omega
  subst e
  interval_cases d
  · exact Finset.disjoint_left.mp h.1 hit hit'
  · exact Finset.disjoint_left.mp h.2.1 hit hit'
  · exact Finset.disjoint_left.mp h.2.2 hit hit'

theorem footprint_point (j : Nat) (chosen : List G) (p : Cell) :
    p ∈ stamp j (footprint chosen) ↔ ∃ g ∈ chosen, p ∈ stamp j g := by
  induction chosen with
  | nil => simp [footprint,stamp_empty]
  | cons g gs ih => simp [footprint,stamp_combine,ih]

theorem selected_from_pool {pool chosen : List G} (s : Selection pool chosen) :
    ∀ g ∈ chosen, g ∈ pool := by
  induction s with
  | nil => simp
  | skip t rest ih =>
    intro g hg
    exact List.mem_cons_of_mem _ (ih g hg)
  | take t rest clear ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih g hg)

theorem selected_disjoint {pool chosen : List G} (s : Selection pool chosen) (j : Nat) :
    ∀ g ∈ chosen, ∀ h ∈ chosen, g ≠ h → Disjoint (stamp j g) (stamp j h) := by
  induction s with
  | nil => simp
  | skip t rest ih => exact ih
  | @take t ts gs rest clear ih =>
    have cross (v : G) (hv : v ∈ gs) : Disjoint (stamp j t) (stamp j v) := by
      apply Finset.disjoint_left.mpr
      intro p ht hp
      exact Finset.disjoint_left.mp (disjoint_stamps j _ _ clear) ht ((footprint_point ..).mpr ⟨v,hv,hp⟩)
    intro g hg v hv ne
    rcases List.mem_cons.mp hg with headG | tailG
    · rcases List.mem_cons.mp hv with headV | tailV
      · exact (ne (headG.trans headV.symm)).elim
      · rw [headG]
        exact cross v tailV
    · rcases List.mem_cons.mp hv with headV | tailV
      · rw [headV]
        exact (cross g tailG).symm
      · exact ih g tailG v tailV ne

def original (chosen : List G) : Family := (chosen.map (stamp 0)).toFinset

theorem in_original (chosen : List G) (s : Tile) :
    s ∈ original chosen ↔ ∃ g ∈ chosen, stamp 0 g=s := by
  simp [original]

theorem original_covered (chosen : List G) :
    covered (original chosen) = stamp 0 (footprint chosen) := by
  ext p
  rw [footprint_point]
  constructor
  · intro hp
    obtain ⟨t,ht,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨g,hg,rfl⟩ := (in_original ..).mp ht
    exact ⟨g,hg,hp⟩
  · rintro ⟨g,hg,hp⟩
    exact Finset.mem_biUnion.mpr ⟨_,(in_original ..).mpr ⟨g,hg,rfl⟩,hp⟩

theorem original_valid {h : Nat} (bound : h ≤ 31) {chosen : List G}
    (s : Selection (tilesAt h) chosen) : IsPacking 33 (original chosen) := by
  constructor
  · intro shape hs
    obtain ⟨g,hg,rfl⟩ := (in_original ..).mp hs
    obtain ⟨i,hi,b,q,rfl⟩ := (mem_tilesAt_iff ..).mp (selected_from_pool s _ hg)
    exact ⟨i,0,bitValue b,bitValue q,by omega,by decide,bit_le b,bit_le q,stamp_tile ..⟩
  · intro a ha b hb ne
    obtain ⟨g,hg,rfl⟩ := (in_original ..).mp ha
    obtain ⟨v,hv,rfl⟩ := (in_original ..).mp hb
    exact selected_disjoint s 0 g hg v hv (fun eq => ne (congrArg (stamp 0) eq))

def picture (chosen : List G) : Family := Packing33Pilot.Symmetry.transform Packing33Pilot.Symmetry.transpose
  (original chosen)

def Thin (F : Family) (height : Nat) : Prop :=
  ∀ t ∈ F, ∃ i < height, ∃ b q : Bool, t = stamp i (tile 0 b q)

theorem picture_thin {h : Nat} {chosen : List G} (s : Selection (tilesAt h) chosen) :
    Thin (picture chosen) h := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨g,hg,rfl⟩ := (in_original ..).mp hu
  obtain ⟨i,hi,b,q,rfl⟩ := (mem_tilesAt_iff ..).mp (selected_from_pool s _ hg)
  refine ⟨i,hi,q,b,?_⟩
  change (stamp 0 (tile i b q)).image Packing33Pilot.Symmetry.transposePoint = stamp i (tile 0 q b)
  rw [stamp_tile,Packing33Pilot.Symmetry.transpose_shape _ _ _ _ (bit_le b) (bit_le q),stamp_tile]

def rasterRows (g : G) (r : Nat) : Rows := (Finset.range 3).filter (fun d => r ∈ lane g d)

def digit (g : G) (r : Nat) : Digit := ⟨encode (rasterRows g r)%8,Nat.mod_lt _ (by decide)⟩

theorem digit_exact (g : G) (r : Nat) : rows (digit g r).val = rasterRows g r := by
  ext d
  change (d ∈ (Finset.range 3).filter (fun i => (encode (rasterRows g r)%2^3).testBit i)) ↔ _
  simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,bit_encode,rasterRows]
  tauto

theorem picture_column (chosen : List G) (c : Nat) :
    (requiredColumn (picture chosen) 3 c).required = rows (digit (footprint chosen) c).val := by
  ext d
  rw [digit_exact]
  simp only [requiredColumn,rasterRows,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hd,hit⟩
    change (d,c) ∈ covered (Packing33Pilot.Symmetry.transform _ _) at hit
    rw [Packing33Pilot.Symmetry.covered_transform,original_covered] at hit
    obtain ⟨⟨u,v⟩,h,eq⟩ := Finset.mem_image.mp hit
    have eu : u=c := congrArg Prod.snd eq
    have ev : v=d := congrArg Prod.fst eq
    subst u
    subst v
    exact ⟨hd,(mem_stamp_lane 0 _ c d hd).mp (by simpa only [Nat.zero_add] using h)⟩
  · rintro ⟨hd,hit⟩
    refine ⟨hd,?_⟩
    change (d,c) ∈ covered (Packing33Pilot.Symmetry.transform _ _)
    rw [Packing33Pilot.Symmetry.covered_transform,original_covered]
    have source : (c,d)∈stamp 0 (footprint chosen) := by
      simpa only [Nat.zero_add] using (mem_stamp_lane 0 (footprint chosen) c d hd).mpr hit
    exact Finset.mem_image.mpr ⟨(c,d),source,rfl⟩

def poolAt (h c : Nat) : List G := if c<h then tilesAt 1 else []

theorem thin_pool_cover {F : Family} {h : Nat} (bound : h ≤ 31) (thin : Thin F h) (c : Nat) :
    poolCover F c (poolAt h c) = columnCover F 3 c := by
  ext p
  constructor
  · intro hp
    obtain ⟨g,hg,gF,hit⟩ := (mem_poolCover ..).mp hp
    by_cases active : c<h
    · rw [poolAt,if_pos active] at hg
      obtain ⟨r,hr,b,q,rfl⟩ := (mem_tilesAt_iff ..).mp hg
      exact (mem_poolCover ..).mpr ⟨_,legal_tile_in_column 3 33 r c b q (by omega) (by omega),gF,hit⟩
    · simp [poolAt,active] at hg
  · intro hp
    obtain ⟨g,hg,gF,hit⟩ := (mem_poolCover ..).mp hp
    obtain ⟨r,_,b,q,rfl⟩ := legal_origin hg
    obtain ⟨i,hi,u,v,eq⟩ := thin _ gF
    rw [stamp_tile,stamp_tile] at eq
    have ids := Packing33Pilot.anchor_orient_injective (bit_le b) (bit_le q) (bit_le u) (bit_le v) eq
    have rowZero : r=0 := ids.1
    have active : c<h := ids.2.1.symm ▸ hi
    refine (mem_poolCover ..).mpr ⟨_,?_,gF,hit⟩
    rw [poolAt,if_pos active]
    exact mem_tilesAt _ _ _ _ (by omega)

theorem thin_group_mem {F : Family} (valid : IsPacking 33 F) (h c : Nat) (bound : h≤31)
    (thin : Thin F h) : actualGroup valid 3 c ∈ groups (poolAt h c) := by
  obtain ⟨ss,sel,eq⟩ := actual_selection valid c (poolAt h c)
  rw [thin_pool_cover bound thin,←actualGroup_stamp valid 3 c] at eq
  exact (stamp_injective c eq) ▸ selected_mem sel

theorem thin_after {F : Family} (valid : IsPacking 33 F) (h c : Nat) (bound : h≤31)
    (thin : Thin F h) (tail : h≤c) : actualGroup valid 3 c=emptyGroup := by
  have mem := thin_group_mem valid h c bound thin
  simpa [poolAt,show ¬c<h by omega,groups] using mem

def letters (g : G) (h : Nat) : Nat → Nat → List RowInput
  | 0, _ => []
  | n+1, c => (decide (h≤c),digit g c) :: letters g h n (c+1)

theorem letter_pool (g : G) (h c : Nat) :
    (physicalColumn (decide (h≤c),digit g c)).pool = poolAt h c := by
  by_cases hc : c<h
  · simp [physicalColumn,poolAt,hc,show ¬h≤c by omega]
  · simp [physicalColumn,poolAt,hc,show h≤c by omega]

theorem physical_picture_walk {h : Nat} {ss : List G} (bound : h≤31) (sel : Selection (tilesAt h) ss)
    (valid : IsPacking 33 (picture ss)) (n c : Nat) :
    physicalWalk (letters (footprint ss) h n c) (pending (aged valid 3 c 2) (aged valid 3 c 1))
      (pending (aged valid 3 (c+n) 2) (aged valid 3 (c+n) 1)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have thin := picture_thin sel
    have tail := ih (c+1)
    have a : aged valid 3 (c+1) 2 = aged valid 3 c 1 := by
      by_cases pos : 1 ≤ c
      · simp only [aged,if_pos pos,if_pos (show 2 ≤ c+1 by omega),show c+1-2 = c-1 by omega]
      · simp only [aged,if_neg pos,if_neg (show ¬ 2 ≤ c+1 by omega)]
    have b : aged valid 3 (c+1) 1 = actualGroup valid 3 c := by simp [aged]
    rw [a,b,show c+1+n = c+(n+1) by omega] at tail
    refine ⟨pending (aged valid 3 c 1) (actualGroup valid 3 c),?_,tail⟩
    apply Finset.mem_image.mpr
    refine ⟨actualGroup valid 3 c,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · rw [letter_pool]
      exact thin_group_mem valid h c bound thin
    · change Fits (Finset.range 3) (rows (digit (footprint ss) c).val)
        (pending (aged valid 3 c 2) (aged valid 3 c 1)) (actualGroup valid 3 c)
      rw [←picture_column ss c]
      exact (fits_pending ..).mpr (actual_fit valid 3 c)

theorem group_word_accepted {h : Nat} (bound : h≤31) {g : G} (mem : g∈groups (tilesAt h)) :
    accept (letters g h (h+2) 0) = true := by
  obtain ⟨ss,sel,rfl⟩ := mem_groups_iff.mp mem
  have originalPacking := original_valid bound sel
  have valid : IsPacking 33 (picture ss) := Packing33Pilot.Symmetry.transform_packing _ originalPacking
  have path := physical_picture_walk bound sel valid (h+2) 0
  have lh : pending (aged valid 3 0 2) (aged valid 3 0 1) = boundary 0 := by
    have a : aged valid 3 0 2=emptyGroup := by simp [aged]
    have b : aged valid 3 0 1=emptyGroup := by simp [aged]
    rw [a,b]
    decide
  have right₀ : aged valid 3 (h+2) 2=emptyGroup := by
    simpa only [aged, if_pos (show 2≤h+2 by omega), show h+2-2=h by omega] using
      thin_after valid h h bound (picture_thin sel) le_rfl
  have right₁ : aged valid 3 (h+2) 1=emptyGroup := by
    simpa only [aged, if_pos (show 1≤h+2 by omega), show h+2-1=h+1 by omega] using
      thin_after valid h (h+1) bound (picture_thin sel) (by omega)
  have endEq : pending emptyGroup emptyGroup = boundary 0 := by decide
  rw [lh,Nat.zero_add,right₀,right₁,endEq] at path
  exact (accept_iff_geometric_path _).mpr ((physicalWalk_iff_evaluate ..).mp path)

end CapDP.RowGeometry
