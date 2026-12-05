import W57LatticeDiscrete

/-! A disjoint tiling of the unit triangular lattice by triples. -/

open Set Metric EuclideanGeometry
open scoped BigOperators
open W57.Lattice

namespace W57.LatticeTriangles

def east (b : Index) : Index := (b.1 + 1, b.2)
def north (b : Index) : Index := (b.1, b.2 + 1)
def tile (b : Index) : Finset Index := {b, east b, north b}
def color (b : Index) : ℤ := (b.1 + 2 * b.2) % 3

def anchor (z : Index) : Index :=
  if color z = 0 then z else if color z = 1 then (z.1 - 1,z.2) else (z.1,z.2 - 1)

theorem mem_tile {b z : Index} : z ∈ tile b ↔ z = b ∨ z = east b ∨ z = north b := by
  simp [tile]

theorem card_tile (b : Index) : (tile b).card = 3 := by
  rcases b with ⟨i,j⟩
  simp [tile, east, north, Prod.ext_iff]

theorem anchor_color (z : Index) : color (anchor z) = 0 := by
  rcases z with ⟨i,j⟩
  by_cases h0 : (i + 2*j) % 3 = 0
  · simpa [anchor, color, h0] using h0
  · by_cases h1 : (i + 2*j) % 3 = 1
    · have hrem : ((i - 1) + 2*j) % 3 = 0 := by omega
      simpa [anchor, color, h0, h1] using hrem
    · have hrem : (i + 2*(j - 1)) % 3 = 0 := by omega
      simpa [anchor, color, h0, h1] using hrem

theorem mem_anchor_tile (z : Index) : z ∈ tile (anchor z) := by
  rcases z with ⟨i,j⟩
  rw [mem_tile]
  unfold anchor
  split_ifs <;> simp [east, north]

theorem anchor_of_mem {b z : Index} (hb : color b = 0) (hz : z ∈ tile b) : anchor z = b := by
  rcases b with ⟨i,j⟩
  have h0 : (i + 2*j) % 3 = 0 := hb
  have h1 : (i+1 + 2*j) % 3 = 1 := by omega
  have h2 : (i + 2*(j+1)) % 3 = 2 := by omega
  rcases mem_tile.mp hz with rfl | rfl | rfl <;> simp [anchor, east, north, color, h0, h1, h2]

/-- The three lattice sites have all three *exact* unit distances. -/
theorem tile_unit_distances (b : Index) :
    dist (point b) (point (east b)) = 1 ∧ dist (point b) (point (north b)) = 1 ∧
      dist (point (east b)) (point (north b)) = 1 := by
  have hunit (x y : Index) (h : quad x y = 1) : dist (point x) (point y) = 1 := by
    have hs := dist_point_sq x y
    rw [h, Int.cast_one] at hs
    nlinarith [dist_nonneg (x := point x) (y := point y)]
  refine ⟨hunit _ _ ?_,hunit _ _ ?_,hunit _ _ ?_⟩ <;> simp [quad,east,north] <;> ring

theorem dist_le_one_of_same_tile {b z w : Index} (hz : z ∈ tile b) (hw : w ∈ tile b) :
    dist (point z) (point w) ≤ 1 := by
  obtain ⟨he, hn, hen⟩ := tile_unit_distances b
  have he' := (dist_comm (point (east b)) (point b)).trans he
  have hn' := (dist_comm (point (north b)) (point b)).trans hn
  have hen' := (dist_comm (point (north b)) (point (east b))).trans hen
  rcases mem_tile.mp hz with rfl | rfl | rfl <;>
    rcases mem_tile.mp hw with rfl | rfl | rfl <;>
    simp [he,hn,hen,he',hn',hen']

/-- Completing each occupied tile adds only immediate neighbors. A set missing
every whole unit triple occupies at most two thirds of the completed sites. -/
theorem complete_cells (X : Finset Index)
    (hfree : ∀ b : Index, ¬ (b ∈ X ∧ east b ∈ X ∧ north b ∈ X)) :
    ∃ B : Finset Index, X ⊆ B ∧ 3 * X.card ≤ 2 * B.card ∧
      ∀ b ∈ B, ∃ x ∈ X, dist (point b) (point x) ≤ 1 := by
  classical
  let K := X.image anchor
  let B := K.biUnion tile
  have hK {b : Index} (hb : b ∈ K) : color b = 0 := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb
    exact anchor_color z
  have hdis : (K : Set Index).PairwiseDisjoint tile := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro z hza hzb
    exact hab ((anchor_of_mem (hK ha) hza).symm.trans (anchor_of_mem (hK hb) hzb))
  have hcardB : B.card = K.card * 3 := by
    dsimp only [B]
    rw [Finset.card_biUnion hdis]
    simp [card_tile]
  have hcardX : X.card ≤ K.card * 2 := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := X) (t := K) (f := anchor) (fun z hz => Finset.mem_image_of_mem anchor hz)
    rw [hsum]
    calc
      _ ≤ ∑ _b ∈ K, 2 := by
        apply Finset.sum_le_sum
        intro b hb
        let F := X.filter (fun x => anchor x = b)
        change F.card ≤ 2
        have hsub : F ⊆ tile b := by
          intro x hx
          have he := (Finset.mem_filter.mp hx).2
          rw [← he]
          exact mem_anchor_tile x
        by_contra! hlt
        have heq : F = tile b := Finset.eq_of_subset_of_card_le hsub (by rw [card_tile]; omega)
        have toX (x : Index) (hx : x ∈ tile b) : x ∈ X := by
          rw [← heq] at hx
          exact (Finset.mem_filter.mp hx).1
        exact hfree b ⟨toX _ (mem_tile.mpr (Or.inl rfl)),
          toX _ (mem_tile.mpr (Or.inr (Or.inl rfl))), toX _ (mem_tile.mpr (Or.inr (Or.inr rfl)))⟩
      _ = K.card * 2 := by simp
  refine ⟨B, ?_, by omega, ?_⟩
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨anchor x, Finset.mem_image_of_mem anchor hx, mem_anchor_tile x⟩
  · intro b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨x, hx, dist_le_one_of_same_tile hba (mem_anchor_tile x)⟩

/-- Complete a triangle-free subset of any congruent copy of the unit lattice,
retaining separation and increasing its diameter by at most two. -/
theorem geometric_completion {X : Finset ℝ²} (f : ℝ² ≃ᵢ ℝ²)
    (hX : ∀ p ∈ X, ∃ z : Index, p = f (point z))
    (hfree : ¬ ∃ p ∈ X, ∃ q ∈ X, ∃ r ∈ X,
      dist p q = 1 ∧ dist p r = 1 ∧ dist q r = 1) :
    ∃ B : Finset ℝ², X ⊆ B ∧ 3 * X.card ≤ 2 * B.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) ≤ diam (X : Set ℝ²) + 2 := by
  classical
  let g (z : Index) := f (point z)
  have hginj : Function.Injective g := f.injective.comp injective_point
  have hgdist (z w : Index) : dist (g z) (g w) = dist (point z) (point w) := f.dist_eq _ _
  let pick (p : ↥X) : Index := Classical.choose (hX p.val p.property)
  have hrep (p : ↥X) : p.val = g (pick p) := Classical.choose_spec (hX p.val p.property)
  let Z := (Finset.univ : Finset ↥X).image pick
  have hZ : Z.image g = X := by
    ext p
    constructor
    · intro hp
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      rw [← hrep x]
      exact x.property
    · intro hp
      let x : ↥X := ⟨p,hp⟩
      exact Finset.mem_image.mpr ⟨pick x, Finset.mem_image_of_mem pick (Finset.mem_univ x), (hrep x).symm⟩
  have zin {z : Index} (hz : z ∈ Z) : g z ∈ X := hZ ▸ Finset.mem_image_of_mem g hz
  have noTile (b : Index) : ¬ (b ∈ Z ∧ east b ∈ Z ∧ north b ∈ Z) := by
    rintro ⟨hb,he,hn⟩
    apply hfree
    refine ⟨g b,zin hb,g (east b),zin he,g (north b),zin hn,?_⟩
    simpa only [hgdist] using tile_unit_distances b
  obtain ⟨Q, hsub, hcount, hnear⟩ := complete_cells Z noTile
  let B := Q.image g
  have hcardZ : Z.card = X.card := by rw [← hZ, Finset.card_image_of_injective _ hginj]
  have hcardB : B.card = Q.card := Finset.card_image_of_injective _ hginj
  have nearX (p : ℝ²) (hp : p ∈ B) : ∃ x ∈ X, dist p x ≤ 1 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,hw,hd⟩ := hnear z hz
    exact ⟨g w,zin hw,(hgdist z w).symm ▸ hd⟩
  refine ⟨B, ?_, by omega, ?_, ?_⟩
  · rw [← hZ]
    exact Finset.image_subset_image hsub
  · intro p hp q hq hne
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hq
    rw [hgdist]
    exact unit_separated z w (fun he => hne (congrArg g he))
  · apply diam_le_of_forall_dist_le (by linarith [diam_nonneg (s := (X : Set ℝ²))])
    intro p hp q hq
    obtain ⟨x,hx,hpx⟩ := nearX p hp
    obtain ⟨y,hy,hqy⟩ := nearX q hq
    have hxy := dist_le_diam_of_mem X.finite_toSet.isBounded (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
    rw [dist_comm q y] at hqy
    linarith [dist_triangle p x q, dist_triangle x y q]

#print axioms tile_unit_distances
#print axioms complete_cells
#print axioms geometric_completion
end W57.LatticeTriangles
