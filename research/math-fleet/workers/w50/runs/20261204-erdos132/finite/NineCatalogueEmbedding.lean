import NineCatalogueGeometry

namespace Erdos132.NineCatalogueGeometry

open Finset Erdos132.PlanarGram Erdos132.Coverage
open Erdos132.PatternRestriction
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A size-nine induced embedding is a permutation of the sites. Its
canonical frequency consequences therefore apply to the original set. -/
theorem from_retained_embedding (A : Finset Plane) (p : Fin 9 ≃ A) (m : Fin 4)
    (c : Colouring 9 4) (x : Fin 4 → ℝ) (injective : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i).val (p j).val = x (c i j))
    (embedding : Embedding (packed 9 (NineCatalogueCounts.code m)) c)
    (few : (A.offDiag.image (fun t => dist t.1 t.2)).card ≤ 4) :
    3 ≤ (rareDistances A).card ∧
    (A.offDiag.image (fun t => dist t.1 t.2)).card = 4 ∧
    ((∀ u ∈ A.offDiag.image (fun t => dist t.1 t.2), pairMultiplicity A u ≤ 11) →
      ∀ z ∈ A, ∀ u ∈ A.offDiag.image (fun t => dist t.1 t.2),
        (A.filter (fun w => dist z w = u)).card = 2) := by
  let reindex : Fin 9 ≃ Fin 9 :=
    Equiv.ofBijective embedding.site (Finite.injective_iff_bijective.mp embedding.site.injective)
  let q := reindex.trans p
  let y := x ∘ embedding.colour
  have yi : Function.Injective y := injective.comp embedding.colour.injective
  have realize (i j : Fin 9) (ij : i < j) :
      sqDist (q i).val (q j).val = y (packed 9 (NineCatalogueCounts.code m) i j) := by
    have h := PatternSoundness.realizes_table (fun z => (p z).val) c x edge
      (embedding.site i) (embedding.site j)
    change sqDist (p (embedding.site i)).val (p (embedding.site j)).val =
      (if embedding.site i = embedding.site j then 0 else
        x (label c (embedding.site i) (embedding.site j))) at h
    rw [if_neg (embedding.site.injective.ne ij.ne), embedding.edges i j ij.ne] at h
    change sqDist (p (embedding.site i)).val (p (embedding.site j)).val =
      x (embedding.colour (packed 9 (NineCatalogueCounts.code m) i j))
    simpa only [label, min_eq_left ij.le, max_eq_right ij.le] using h
  exact ⟨three_rare A q m y yi realize, regular_if_small A q m y yi realize few⟩

end Erdos132.NineCatalogueGeometry

#print axioms Erdos132.NineCatalogueGeometry.from_retained_embedding
