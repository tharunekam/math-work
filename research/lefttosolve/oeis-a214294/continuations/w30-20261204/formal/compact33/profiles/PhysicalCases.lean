import SymmetryCounts
import CornerTwo

/-! Physical corner bounds, credited to the checked finite corner theorem from
upstream PR149898, and the exhaustive whole-board reduction. -/
namespace Packing33Pilot.PhysicalCases
open OMA.S_oeis_a214294 Packing33Pilot.Budget Packing33Pilot.Symmetry

def cornerPoint (p : Fin 81) : Cell := (p.val / 9,p.val % 9)

theorem cornerPoint_injective : Function.Injective cornerPoint := by
  intro p q eq
  apply Fin.ext
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  dsimp [cornerPoint] at first second
  omega

theorem northwest_two {F : Family} (valid : IsPacking 33 F) :
    2 ≤ (ofHoles (holes 33 F)).nw := by
  obtain ⟨p,q,distinct,hp,hq⟩ := VPentominoCorner.two_holes 33 F valid
  have member (x : Fin 81) (free : ∀ u ∈ F, cornerPoint x ∉ u) :
      cornerPoint x ∈ ((holes 33 F).filter (fun r => r.1 < 16)).filter (fun r => r.2 < 16) := by
    have bound := x.isLt
    have inside : cornerPoint x ∈ board 33 := mem_board.mpr (by dsimp [cornerPoint]; omega)
    have uncovered : cornerPoint x ∉ covered F := by
      intro hit
      obtain ⟨u,hu,point⟩ := Finset.mem_biUnion.mp hit
      exact free u hu point
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨inside,uncovered⟩,by dsimp [cornerPoint]; omega⟩,
      by dsimp [cornerPoint]; omega⟩
  have pq : cornerPoint p ≠ cornerPoint q := fun e => distinct (cornerPoint_injective e)
  change 2 ≤ (((holes 33 F).filter (fun r => r.1 < 16)).filter (fun r => r.2 < 16)).card
  calc
    2 = ({cornerPoint p,cornerPoint q} : Tile).card := by simp [pq]
    _ ≤ _ := Finset.card_le_card (by
      intro r hr
      rcases Finset.mem_insert.mp hr with eq | hr
      · subst r
        exact member p hp
      · have eq := Finset.mem_singleton.mp hr
        subst r
        exact member q hq)

theorem southwest_two {F : Family} (valid : IsPacking 33 F) :
    2 ≤ (ofHoles (holes 33 F)).sw := by
  have h := northwest_two (transform_packing reflectRow valid)
  simpa only [counts_reflectRow valid,reflectRowCounts] using h

theorem northeast_two {F : Family} (valid : IsPacking 33 F) :
    2 ≤ (ofHoles (holes 33 F)).ne := by
  have h := southwest_two (transform_packing transpose valid)
  simpa only [counts_transpose valid,transposeCounts] using h

theorem southeast_two {F : Family} (valid : IsPacking 33 F) :
    2 ≤ (ofHoles (holes 33 F)).se := by
  have h := northeast_two (transform_packing reflectRow valid)
  simpa only [counts_reflectRow valid,reflectRowCounts] using h

theorem corners_two {F : Family} (valid : IsPacking 33 F) :
    cornersAtLeastTwo (ofHoles (holes 33 F)) :=
  ⟨northwest_two valid,northeast_two valid,southwest_two valid,southeast_two valid⟩

theorem caps_five
    (upper : ∀ F : Family, IsPacking 33 F →
      5 ≤ ((holes 33 F).filter (fun p => p.1 < 16)).card)
    {F : Family} (valid : IsPacking 33 F) :
    capsAtLeast (ofHoles (holes 33 F)) 5 := by
  have top {G : Family} (good : IsPacking 33 G) :
      5 ≤ (ofHoles (holes 33 G)).nw + (ofHoles (holes 33 G)).north +
        (ofHoles (holes 33 G)).ne := by
    rw [top_count]
    exact upper G good
  have bottom := top (transform_packing reflectRow valid)
  have left := top (transform_packing transpose valid)
  have right := top (transform_packing reflectRow (transform_packing transpose valid))
  refine ⟨top valid,?_,?_,?_⟩
  · simpa only [counts_reflectRow valid,reflectRowCounts] using bottom
  · simpa only [counts_transpose valid,transposeCounts] using left
  · simpa only [counts_reflectRow (transform_packing transpose valid),
      counts_transpose valid,reflectRowCounts,transposeCounts] using right

def CanonicalSeven (q : Counts) : Prop :=
  sevenShape q ∧ (q.nw=2 ∨ q.nw=3)

theorem seven_reflect (q : Counts) (shape : sevenShape q) :
    sevenShape (reflectRowCounts q) := by
  obtain ⟨n,w,c,e,s,patterns⟩ := shape
  rcases patterns with p | p | p | p <;>
    simp_all only [sevenShape,reflectRowCounts]

theorem normalize_seven {F : Family} (valid : IsPacking 33 F)
    (shape : sevenShape (ofHoles (holes 33 F))) :
    ∃ G : Family, IsPacking 33 G ∧ (holes 33 G).card = (holes 33 F).card ∧
      CanonicalSeven (ofHoles (holes 33 G)) := by
  by_cases small : (ofHoles (holes 33 F)).nw=2 ∨ (ofHoles (holes 33 F)).nw=3
  · exact ⟨F,valid,rfl,shape,small⟩
  · have southwest : (ofHoles (holes 33 F)).sw=2 ∨ (ofHoles (holes 33 F)).sw=3 := by
      obtain ⟨_,_,_,_,_,patterns⟩ := shape
      rcases patterns with p | p | p | p <;> omega
    refine ⟨transform reflectRow F,transform_packing reflectRow valid,
      holes_card reflectRow valid,?_,?_⟩
    · rw [counts_reflectRow valid]
      exact seven_reflect _ shape
    · simpa only [counts_reflectRow valid,reflectRowCounts] using southwest

/-- These five finite geometric obligations suffice for the exact registered root.
The finite certificates must still be supplied; no existence is asserted here. -/
theorem no_fourteen
    (upper : ∀ F : Family, IsPacking 33 F →
      5 ≤ ((holes 33 F).filter (fun p => p.1 < 16)).card)
    (five : ∀ F : Family, IsPacking 33 F → (holes 33 F).card=14 →
      ((holes 33 F).filter (fun p => p.1 < 16)).card=5 → False)
    (six : ∀ F : Family, IsPacking 33 F → (holes 33 F).card=14 →
      ((holes 33 F).filter (fun p => p.1 < 16)).card=6 → False)
    (seven : ∀ F : Family, IsPacking 33 F → (holes 33 F).card=14 →
      CanonicalSeven (ofHoles (holes 33 F)) → False)
    {F : Family} (valid : IsPacking 33 F) : (holes 33 F).card ≠ 14 := by
  intro fourteen
  have split := cap_split_of_holes (holes 33 F) fourteen (corners_two valid) (caps_five upper valid)
  rcases split with first | ⟨_,second⟩ | last
  · obtain ⟨G,good,equal,cap⟩ := normalize_cap valid 5 first
    exact five G good (equal.trans fourteen) (by simpa only [top_count] using cap)
  · obtain ⟨G,good,equal,cap⟩ := normalize_cap valid 6 second
    exact six G good (equal.trans fourteen) (by simpa only [top_count] using cap)
  · obtain ⟨G,good,equal,canonical⟩ := normalize_seven valid last
    exact seven G good (equal.trans fourteen) canonical

theorem root_of_physical_refutation
    (excluded : ∀ F : Family, IsPacking 33 F → (holes 33 F).card ≠ 14) :
    ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  have upper : OMA.S_oeis_a214294.a 33 ≤ 214 := by
    unfold OMA.S_oeis_a214294.a
    apply csSup_le'
    rintro k ⟨F,valid,rfl⟩
    by_contra! large
    obtain ⟨G,good,_,fourteen⟩ := exact_fourteen_subpacking valid (by omega)
    exact excluded G good fourteen
  intro conjecture
  have lower := conjecture 33 (by decide)
  norm_num at lower
  omega

end Packing33Pilot.PhysicalCases
