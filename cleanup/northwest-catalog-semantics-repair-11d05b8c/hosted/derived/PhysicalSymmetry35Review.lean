import Geometry35

/-!
Two actual physical symmetries of the official 35 by 35 V-pentomino model.

Transpose and row reflection transport whole footprints, legal placements,
packings, covered cells and holes. Their corner-budget actions use the order
(NW, NE, SW, SE), excluding row 17 and column 17 from the four corners.

The reflection is extended by the identity outside rows 0..34, so it is an
involution on all natural-number coordinates. On the physical board it is
exactly (r,c) ↦ (34-r,c). No finite budget classification, CNF correspondence,
catalog theorem or target-level conclusion is assumed or asserted here.
This source is prepared but uncompiled; a real pinned Lean run is required.
-/

open OMA.S_oeis_a214294

namespace Packing35.PhysicalSymmetryReview

def transposeCell (p : Cell) : Cell := (p.2, p.1)

def flipRow (r : ℕ) : ℕ := if r < 35 then 34 - r else r

def reflectCell (p : Cell) : Cell := (flipRow p.1, p.2)

def mapTile (f : Cell → Cell) (s : Tile) : Tile := s.image f

def mapFamily (f : Cell → Cell) (F : Family) : Family := F.image (mapTile f)

theorem transposeCell_involutive : Function.Involutive transposeCell := by
  rintro ⟨r, c⟩
  rfl

theorem flipRow_involutive : Function.Involutive flipRow := by
  intro r
  by_cases inside : r < 35
  · have reflected_inside : 34 - r < 35 := by omega
    simp only [flipRow, if_pos inside, if_pos reflected_inside]
    omega
  · simp [flipRow, inside]

theorem flipRow_inside (r : ℕ) : flipRow r < 35 ↔ r < 35 := by
  by_cases inside : r < 35
  · simp only [flipRow, if_pos inside]
    omega
  · simp [flipRow, inside]

theorem reflectCell_involutive : Function.Involutive reflectCell := by
  rintro ⟨r, c⟩
  change (flipRow (flipRow r), c) = (r, c)
  exact congrArg (fun s : ℕ => (s, c)) (flipRow_involutive r)

theorem cell_injective (f : Cell → Cell) (involutive : Function.Involutive f) :
    Function.Injective f := by
  intro p q same
  have twice := congrArg f same
  simpa only [involutive p, involutive q] using twice

theorem mem_mapTile_iff (f : Cell → Cell) (involutive : Function.Involutive f)
    (s : Tile) (p : Cell) : p ∈ mapTile f s ↔ f p ∈ s := by
  constructor
  · intro member
    obtain ⟨q, hq, same⟩ := Finset.mem_image.mp member
    rw [← same, involutive q]
    exact hq
  · intro member
    exact Finset.mem_image.mpr ⟨f p, member, involutive p⟩

theorem mapTile_twice (f : Cell → Cell) (involutive : Function.Involutive f)
    (s : Tile) : mapTile f (mapTile f s) = s := by
  ext p
  rw [mem_mapTile_iff f involutive, mem_mapTile_iff f involutive, involutive p]

theorem mapTile_injective (f : Cell → Cell) (involutive : Function.Involutive f) :
    Function.Injective (mapTile f) := by
  intro s t same
  have twice := congrArg (mapTile f) same
  simpa only [mapTile_twice f involutive s, mapTile_twice f involutive t] using twice

theorem mapTile_card (f : Cell → Cell) (involutive : Function.Involutive f)
    (s : Tile) : (mapTile f s).card = s.card := by
  exact Finset.card_image_of_injective s (cell_injective f involutive)

theorem mapFamily_card (f : Cell → Cell) (involutive : Function.Involutive f)
    (F : Family) : (mapFamily f F).card = F.card := by
  exact Finset.card_image_of_injective F (mapTile_injective f involutive)

theorem mapTile_disjoint_iff (f : Cell → Cell) (involutive : Function.Involutive f)
    (s t : Tile) : Disjoint (mapTile f s) (mapTile f t) ↔ Disjoint s t := by
  constructor
  · intro disjoint
    apply Finset.disjoint_left.mpr
    intro p hs ht
    have left : f p ∈ mapTile f s := Finset.mem_image.mpr ⟨p, hs, rfl⟩
    have right : f p ∈ mapTile f t := Finset.mem_image.mpr ⟨p, ht, rfl⟩
    exact (Finset.disjoint_left.mp disjoint) left right
  · intro disjoint
    apply Finset.disjoint_left.mpr
    intro p hs ht
    exact (Finset.disjoint_left.mp disjoint)
      ((mem_mapTile_iff f involutive s p).mp hs)
      ((mem_mapTile_iff f involutive t p).mp ht)

theorem transpose_mem_board (p : Cell) :
    transposeCell p ∈ board 35 ↔ p ∈ board 35 := by
  rcases p with ⟨r, c⟩
  simp [transposeCell, mem_board, and_comm]

theorem reflect_mem_board (p : Cell) :
    reflectCell p ∈ board 35 ↔ p ∈ board 35 := by
  rcases p with ⟨r, c⟩
  simp [reflectCell, mem_board, flipRow_inside]

theorem reflectCell_on_board {p : Cell} (inside : p ∈ board 35) :
    reflectCell p = (34 - p.1, p.2) := by
  have row_inside := (mem_board.mp inside).1
  simp [reflectCell, flipRow, row_inside]

theorem rotate90_cell_on_board {p : Cell} (inside : p ∈ board 35) :
    reflectCell (transposeCell p) = (34 - p.2, p.1) := by
  have transposed_inside := (transpose_mem_board p).mpr inside
  simpa only [transposeCell] using reflectCell_on_board transposed_inside

/-- Transpose swaps anchors and arm orientations without clipping any cell. -/
theorem transpose_shape (i j a b : ℕ) :
    mapTile transposeCell (vCells i j a b) = vCells j i b a := by
  simp [mapTile, vCells, Finset.image_union, Finset.image_image,
    Function.comp_def, transposeCell, Finset.union_comm]

/-- Row reflection sends anchor i to 32-i and row orientation a to 1-a. -/
theorem reflect_shape (i j a b : ℕ) (fits : i + 3 ≤ 35)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    mapTile reflectCell (vCells i j a b) = vCells (32 - i) j (1 - a) b := by
  have reflected_orientation : 1 - a ≤ 1 := by omega
  ext p
  rw [mem_mapTile_iff reflectCell reflectCell_involutive]
  rcases p with ⟨r, c⟩
  change (flipRow r, c) ∈ vCells i j a b ↔
    (r, c) ∈ vCells (32 - i) j (1 - a) b
  rw [mem_shape ha hb, mem_shape reflected_orientation hb]
  by_cases inside : r < 35
  · simp only [flipRow, if_pos inside]
    omega
  · simp only [flipRow, if_neg inside]
    omega

theorem transpose_legal {s : Tile} (legal : s ∈ placements 35) :
    mapTile transposeCell s ∈ placements 35 := by
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := legal
  exact ⟨j, i, b, a, hj, hi, hb, ha, transpose_shape i j a b⟩

theorem reflect_legal {s : Tile} (legal : s ∈ placements 35) :
    mapTile reflectCell s ∈ placements 35 := by
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := legal
  exact ⟨32 - i, j, 1 - a, b, by omega, hj, by omega, hb,
    reflect_shape i j a b hi ha hb⟩

/-- Whole-tile image preserves a packing when it preserves legal placements. -/
theorem mapFamily_isPacking (f : Cell → Cell) (involutive : Function.Involutive f)
    (legal : ∀ s ∈ placements 35, mapTile f s ∈ placements 35)
    {F : Family} (packing : IsPacking 35 F) : IsPacking 35 (mapFamily f F) := by
  constructor
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact legal t (packing.1 t ht)
  · intro s hs t ht different
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have original_different : a ≠ b := by
      intro same
      exact different (congrArg (mapTile f) same)
    exact (mapTile_disjoint_iff f involutive a b).mpr
      (packing.2 ha hb original_different)

theorem transpose_isPacking {F : Family} (packing : IsPacking 35 F) :
    IsPacking 35 (mapFamily transposeCell F) := by
  exact mapFamily_isPacking transposeCell transposeCell_involutive
    (fun _ legal => transpose_legal legal) packing

theorem reflect_isPacking {F : Family} (packing : IsPacking 35 F) :
    IsPacking 35 (mapFamily reflectCell F) := by
  exact mapFamily_isPacking reflectCell reflectCell_involutive
    (fun _ legal => reflect_legal legal) packing

theorem covered_mapFamily (f : Cell → Cell) (involutive : Function.Involutive f)
    (F : Family) : covered (mapFamily f F) = mapTile f (covered F) := by
  ext p
  rw [mem_mapTile_iff f involutive]
  constructor
  · intro member
    obtain ⟨s, hs, hps⟩ := Finset.mem_biUnion.mp member
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_biUnion.mpr
      ⟨t, ht, (mem_mapTile_iff f involutive t p).mp hps⟩
  · intro member
    obtain ⟨s, hs, hps⟩ := Finset.mem_biUnion.mp member
    refine Finset.mem_biUnion.mpr
      ⟨mapTile f s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    exact (mem_mapTile_iff f involutive s p).mpr hps

theorem holes_mapFamily (f : Cell → Cell) (involutive : Function.Involutive f)
    (board_preserved : ∀ p, f p ∈ board 35 ↔ p ∈ board 35) (F : Family) :
    holes 35 (mapFamily f F) = mapTile f (holes 35 F) := by
  ext p
  rw [mem_mapTile_iff f involutive]
  simp only [holes, Finset.mem_sdiff, covered_mapFamily f involutive,
    mem_mapTile_iff f involutive, board_preserved]

theorem holes_card_mapFamily (f : Cell → Cell) (involutive : Function.Involutive f)
    (board_preserved : ∀ p, f p ∈ board 35 ↔ p ∈ board 35) (F : Family) :
    (holes 35 (mapFamily f F)).card = (holes 35 F).card := by
  rw [holes_mapFamily f involutive board_preserved]
  exact mapTile_card f involutive (holes 35 F)

theorem mapTile_inter (f : Cell → Cell) (involutive : Function.Involutive f)
    (s t : Tile) : mapTile f (s ∩ t) = mapTile f s ∩ mapTile f t := by
  ext p
  simp only [Finset.mem_inter, mem_mapTile_iff f involutive]

/-- Full board packing, tile count and actual hole count are preserved. -/
theorem transpose_preserves {F : Family} (packing : IsPacking 35 F) :
    IsPacking 35 (mapFamily transposeCell F) ∧
      (mapFamily transposeCell F).card = F.card ∧
      (holes 35 (mapFamily transposeCell F)).card = (holes 35 F).card := by
  exact ⟨transpose_isPacking packing,
    mapFamily_card transposeCell transposeCell_involutive F,
    holes_card_mapFamily transposeCell transposeCell_involutive transpose_mem_board F⟩

/-- Full board packing, tile count and actual hole count are preserved. -/
theorem reflect_preserves {F : Family} (packing : IsPacking 35 F) :
    IsPacking 35 (mapFamily reflectCell F) ∧
      (mapFamily reflectCell F).card = F.card ∧
      (holes 35 (mapFamily reflectCell F)).card = (holes 35 F).card := by
  exact ⟨reflect_isPacking packing,
    mapFamily_card reflectCell reflectCell_involutive F,
    holes_card_mapFamily reflectCell reflectCell_involutive reflect_mem_board F⟩

theorem rotate90_preserves {F : Family} (packing : IsPacking 35 F) :
    IsPacking 35 (mapFamily reflectCell (mapFamily transposeCell F)) ∧
      (mapFamily reflectCell (mapFamily transposeCell F)).card = F.card ∧
      (holes 35 (mapFamily reflectCell (mapFamily transposeCell F))).card =
        (holes 35 F).card := by
  obtain ⟨transposed, tile_count, hole_count⟩ := transpose_preserves packing
  obtain ⟨rotated, tile_count', hole_count'⟩ := reflect_preserves transposed
  exact ⟨rotated, tile_count'.trans tile_count, hole_count'.trans hole_count⟩

/-- A corner omits the central row and column; false means north or west. -/
def corner (south east : Bool) : Tile :=
  (board 35).filter (fun p =>
    (if south then 17 < p.1 else p.1 < 17) ∧
    (if east then 17 < p.2 else p.2 < 17))

def regionBudget (region : Tile) (F : Family) : ℕ := (region ∩ holes 35 F).card

/-- Right-associated tuple in the shared NW, NE, SW, SE convention. -/
def budgets (F : Family) : ℕ × ℕ × ℕ × ℕ :=
  (regionBudget (corner false false) F,
   regionBudget (corner false true) F,
   regionBudget (corner true false) F,
   regionBudget (corner true true) F)

theorem transpose_corner (south east : Bool) :
    mapTile transposeCell (corner south east) = corner east south := by
  ext p
  rw [mem_mapTile_iff transposeCell transposeCell_involutive]
  rcases p with ⟨r, c⟩
  simp only [corner, Finset.mem_filter, mem_board, transposeCell]
  tauto

theorem reflect_corner (south east : Bool) :
    mapTile reflectCell (corner south east) = corner (!south) east := by
  ext p
  rw [mem_mapTile_iff reflectCell reflectCell_involutive]
  rcases p with ⟨r, c⟩
  cases south <;> cases east <;> by_cases inside : r < 35 <;>
    simp [corner, mem_board, reflectCell, flipRow, inside] <;> omega

theorem regionBudget_mapFamily (f : Cell → Cell) (involutive : Function.Involutive f)
    (board_preserved : ∀ p, f p ∈ board 35 ↔ p ∈ board 35)
    (region : Tile) (F : Family) :
    regionBudget (mapTile f region) (mapFamily f F) = regionBudget region F := by
  unfold regionBudget
  rw [holes_mapFamily f involutive board_preserved,
    ← mapTile_inter f involutive region (holes 35 F)]
  exact mapTile_card f involutive (region ∩ holes 35 F)

theorem transpose_cornerBudget (south east : Bool) (F : Family) :
    regionBudget (corner south east) (mapFamily transposeCell F) =
      regionBudget (corner east south) F := by
  have transported := regionBudget_mapFamily transposeCell transposeCell_involutive
    transpose_mem_board (corner east south) F
  rw [transpose_corner] at transported
  exact transported

theorem reflect_cornerBudget (south east : Bool) (F : Family) :
    regionBudget (corner south east) (mapFamily reflectCell F) =
      regionBudget (corner (!south) east) F := by
  have transported := regionBudget_mapFamily reflectCell reflectCell_involutive
    reflect_mem_board (corner (!south) east) F
  rw [reflect_corner] at transported
  simpa using transported

/-- Source permutation (0,2,1,3): NW, SW, NE, SE. -/
theorem transpose_budgets (F : Family) :
    budgets (mapFamily transposeCell F) =
      ((budgets F).1, (budgets F).2.2.1, (budgets F).2.1, (budgets F).2.2.2) := by
  simp only [budgets, transpose_cornerBudget]

/-- Source permutation (2,3,0,1): SW, SE, NW, NE. -/
theorem reflect_budgets (F : Family) :
    budgets (mapFamily reflectCell F) =
      ((budgets F).2.2.1, (budgets F).2.2.2, (budgets F).1, (budgets F).2.1) := by
  simp only [budgets, reflect_cornerBudget] <;> rfl

/-- Reflection after transpose is the convention (r,c) ↦ (34-c,r) on the board. -/
theorem rotate90_budgets (F : Family) :
    budgets (mapFamily reflectCell (mapFamily transposeCell F)) =
      ((budgets F).2.1, (budgets F).2.2.2, (budgets F).1, (budgets F).2.2.1) := by
  simp only [reflect_budgets, transpose_budgets]

#print axioms transposeCell_involutive
#print axioms flipRow_involutive
#print axioms flipRow_inside
#print axioms reflectCell_involutive
#print axioms cell_injective
#print axioms mem_mapTile_iff
#print axioms mapTile_twice
#print axioms mapTile_injective
#print axioms mapTile_card
#print axioms mapFamily_card
#print axioms mapTile_disjoint_iff
#print axioms transpose_mem_board
#print axioms reflect_mem_board
#print axioms reflectCell_on_board
#print axioms rotate90_cell_on_board
#print axioms transpose_shape
#print axioms reflect_shape
#print axioms transpose_legal
#print axioms reflect_legal
#print axioms mapFamily_isPacking
#print axioms transpose_isPacking
#print axioms reflect_isPacking
#print axioms covered_mapFamily
#print axioms holes_mapFamily
#print axioms holes_card_mapFamily
#print axioms mapTile_inter
#print axioms transpose_preserves
#print axioms reflect_preserves
#print axioms rotate90_preserves
#print axioms transpose_corner
#print axioms reflect_corner
#print axioms regionBudget_mapFamily
#print axioms transpose_cornerBudget
#print axioms reflect_cornerBudget
#print axioms transpose_budgets
#print axioms reflect_budgets
#print axioms rotate90_budgets

end Packing35.PhysicalSymmetryReview
