import Projection35Review
import Encoding35

/-!
Physical soundness of region exact-cover core clauses.

The indexed catalog keeps whole footprints of tiles that meet the region.
Completeness and injectivity of that catalog are explicit geometric obligations.
Hole variables are the actual physical board holes restricted to the region.
There is no supplied core-CNF-satisfaction premise.

This is a generic semantic bridge, not an assertion that the saved C3333
catalog, variable numbering, clauses, counters, strengthenings or certificates
meet these obligations. This source has not been compiled by Lean.
-/

open OMA.S_oeis_a214294 Std.Sat
open Packing35.ProjectionReview

namespace Packing35.RegionEncodingReview

universe u

inductive Variable (ι : Type u)
  | place (index : ι)
  | hole (cell : Cell)
  deriving DecidableEq

/-- Every legal whole tile meeting the region occurs in the indexed catalog. -/
def CatalogComplete {ι : Type u} (n : ℕ) (region : Tile)
    (catalog : List ι) (shape : ι → Tile) : Prop :=
  ∀ tile ∈ placements n, (tile ∩ region).Nonempty →
    ∃ index ∈ catalog, shape index = tile

/-- Different catalog indices represent different whole physical tiles. -/
def CatalogInjective {ι : Type u} (catalog : List ι) (shape : ι → Tile) : Prop :=
  ∀ i ∈ catalog, ∀ j ∈ catalog, shape i = shape j → i = j

/-- Tiles are selected by full-footprint projection; holes are physical holes. -/
def valuation {ι : Type u} (n : ℕ) (region : Tile) (F : Family)
    (shape : ι → Tile) : Variable ι → Bool
  | .place index => decide (shape index ∈ project region F)
  | .hole cell => decide (cell ∈ region ∩ holes n F)

def candidatesAt {ι : Type u} (catalog : List ι) (shape : ι → Tile)
    (cell : Cell) : List ι :=
  catalog.filter (fun index => decide (cell ∈ shape index))

inductive Primitive (ι : Type u)
  | cover (cell : Cell)
  | conflict (i j : ι)
  | tileHole (index : ι) (cell : Cell)

def Primitive.valid {ι : Type u} (catalog : List ι) (shape : ι → Tile)
    (region : Tile) : Primitive ι → Prop
  | .cover cell => cell ∈ region
  | .conflict i j => i ∈ catalog ∧ j ∈ catalog ∧ i ≠ j ∧
      ¬ Disjoint (shape i) (shape j)
  | .tileHole index cell => index ∈ catalog ∧ cell ∈ region ∧ cell ∈ shape index

def Primitive.clause {ι : Type u} (catalog : List ι) (shape : ι → Tile) :
    Primitive ι → CNF.Clause (Variable ι)
  | .cover cell =>
      ((candidatesAt catalog shape cell).map fun index =>
        (Variable.place index, true)) ++ [(Variable.hole cell, true)]
  | .conflict i j => [(Variable.place i, false), (Variable.place j, false)]
  | .tileHole index cell => [(Variable.place index, false), (Variable.hole cell, false)]

/-- Catalog completeness supplies an index for each retained physical tile. -/
theorem project_tile_representable {ι : Type u} {n : ℕ} {region : Tile}
    {F : Family} {catalog : List ι} {shape : ι → Tile}
    (hF : IsPacking n F) (complete : CatalogComplete n region catalog shape)
    {tile : Tile} (selected : tile ∈ project region F) :
    ∃ index ∈ catalog, shape index = tile := by
  exact complete tile (hF.1 tile (project_subset region F selected))
    (Finset.mem_filter.mp selected).2

/-- The hole valuation agrees with the projected local hole set. -/
theorem hole_value_iff {ι : Type u} {n : ℕ} {region : Tile} {F : Family}
    {shape : ι → Tile} (inside : region ⊆ board n) (cell : Cell) :
    valuation n region F shape (.hole cell) = true ↔
      cell ∈ regionHoles region F := by
  rw [regionHoles_eq region F inside]
  simp [valuation]

/-- An official packing satisfies every valid region core clause. -/
theorem Primitive.physical {ι : Type u} {n : ℕ} {region : Tile}
    {F : Family} {catalog : List ι} {shape : ι → Tile}
    (hF : IsPacking n F) (inside : region ⊆ board n)
    (complete : CatalogComplete n region catalog shape)
    (injective : CatalogInjective catalog shape)
    (q : Primitive ι) (good : Primitive.valid catalog shape region q) :
    (Primitive.clause catalog shape q).eval (valuation n region F shape) = true := by
  cases q with
  | cover cell =>
    rcases region_covered_or_hole region F cell good with hole | ⟨tile, ht, hct⟩
    · have actual : cell ∈ region ∩ holes n F := by
        rw [← regionHoles_eq region F inside]
        exact hole
      apply List.any_eq_true.mpr
      refine ⟨(Variable.hole cell, true), ?_, by simp [valuation, actual]⟩
      exact List.mem_append_right _ (by simp)
    · obtain ⟨index, hi, same⟩ := project_tile_representable hF complete ht
      have selected : shape index ∈ project region F := by simpa [same] using ht
      have hits : cell ∈ shape index := by simpa [same] using hct
      apply List.any_eq_true.mpr
      refine ⟨(Variable.place index, true), ?_, by simp [valuation, selected]⟩
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨index, by simp [candidatesAt, hi, hits], rfl⟩)
  | conflict i j =>
    obtain ⟨hi, hj, different, clash⟩ := good
    by_cases hs : shape i ∈ project region F <;>
      by_cases ht : shape j ∈ project region F
    · have disjoint := (project_isPacking region hF).2 hs ht
        (fun same => different (injective i hi j hj same))
      exact False.elim (clash disjoint)
    all_goals simp [Primitive.clause, valuation, hs, ht]
  | tileHole index cell =>
    obtain ⟨_, _, hits⟩ := good
    by_cases hs : shape index ∈ project region F <;>
      by_cases hp : cell ∈ region ∩ holes n F
    · have cov : cell ∈ covered F :=
        Finset.mem_biUnion.mpr ⟨shape index, project_subset region F hs, hits⟩
      exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).2).2 cov)
    all_goals simp [Primitive.clause, valuation, hs, hp]

def formula {ι : Type u} (catalog : List ι) (shape : ι → Tile)
    (qs : List (Primitive ι)) : CNF (Variable ι) :=
  ⟨(qs.map (Primitive.clause catalog shape)).toArray⟩

/-- Formula satisfaction is derived, rather than assumed, from physical data. -/
theorem formula_physical {ι : Type u} {n : ℕ} {region : Tile}
    {F : Family} {catalog : List ι} {shape : ι → Tile}
    (hF : IsPacking n F) (inside : region ⊆ board n)
    (complete : CatalogComplete n region catalog shape)
    (injective : CatalogInjective catalog shape)
    (qs : List (Primitive ι))
    (good : ∀ q ∈ qs, Primitive.valid catalog shape region q) :
    (formula catalog shape qs).eval (valuation n region F shape) = true := by
  simp only [formula, CNF.eval, List.all_toArray, List.all_eq_true, List.mem_map]
  rintro c ⟨q, hq, rfl⟩
  exact Primitive.physical hF inside complete injective q (good q hq)

/-- An injectively numbered region core CNF cannot refute a physical packing.
Identification with any saved numeric CNF remains a separate obligation. -/
theorem physical_not_unsat_relabel {ι : Type u} {n : ℕ} {region : Tile}
    {F : Family} {catalog : List ι} {shape : ι → Tile}
    (hF : IsPacking n F) (inside : region ⊆ board n)
    (complete : CatalogComplete n region catalog shape)
    (injective : CatalogInjective catalog shape)
    (qs : List (Primitive ι))
    (good : ∀ q ∈ qs, Primitive.valid catalog shape region q)
    (code : Variable ι → ℕ) (code_injective : Function.Injective code) :
    ¬ ((formula catalog shape qs).relabel code).Unsat := by
  intro unsat
  have original := (CNF.unsat_relabel_iff
    (f := formula catalog shape qs) (r := code)
    (fun _ _ same => code_injective same)).mp unsat
  have sat := formula_physical hF inside complete injective qs good
  simpa [sat] using original (valuation n region F shape)

#print axioms project_tile_representable
#print axioms hole_value_iff
#print axioms Primitive.physical
#print axioms formula_physical
#print axioms physical_not_unsat_relabel

end Packing35.RegionEncodingReview
