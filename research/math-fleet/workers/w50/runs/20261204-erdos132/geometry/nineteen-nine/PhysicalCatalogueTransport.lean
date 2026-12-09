import PaletteEncoding
import PatternRestriction

namespace Erdos132.PhysicalCatalogueTransport

open Finset Erdos132.PlanarGram Erdos132.PatternRestriction
open scoped Classical

/-- A catalogue pattern realized by distinct sites inside the specified ambient set. -/
def Contains (A : Finset Plane) {n k : Nat} (c : Colouring n k) : Prop :=
  ∃ (p : Fin n → Plane) (x : Fin k → ℝ),
    Function.Injective p ∧ Function.Injective x ∧
    (∀ i, p i ∈ A) ∧
    ∀ i j, i < j → sqDist (p i) (p j) = x (c i j)

theorem realizable {A : Finset Plane} {n k : Nat} {c : Colouring n k}
    (actual : Contains A c) : Realizable c := by
  obtain ⟨p, x, hp, hx, _, edges⟩ := actual
  exact ⟨p, x, hp, hx, edges⟩

theorem monotone {A B : Finset Plane} {n k : Nat} {c : Colouring n k}
    (sub : A ⊆ B) (actual : Contains A c) : Contains B c := by
  obtain ⟨p, x, hp, hx, inside, edges⟩ := actual
  exact ⟨p, x, hp, hx, fun i => sub (inside i), edges⟩

/-- Site and color embeddings retain the enclosing set used by extension certificates. -/
theorem restrict {A : Finset Plane} {m a n b : Nat}
    {c : Colouring m a} {d : Colouring n b}
    (embedding : Embedding c d) (actual : Contains A d) : Contains A c := by
  obtain ⟨p, x, hp, hx, inside, edges⟩ := actual
  refine ⟨p ∘ embedding.site, x ∘ embedding.colour,
    hp.comp embedding.site.injective, hx.comp embedding.colour.injective,
    (fun i => inside (embedding.site i)), ?_⟩
  intro i j hij
  have different : embedding.site i ≠ embedding.site j :=
    embedding.site.injective.ne hij.ne
  have measured := Erdos132.PatternSoundness.realizes_table p d x edges
    (embedding.site i) (embedding.site j)
  change sqDist (p (embedding.site i)) (p (embedding.site j)) =
    x (embedding.colour (c i j))
  change sqDist (p (embedding.site i)) (p (embedding.site j)) =
    (if embedding.site i = embedding.site j then 0
      else x (label d (embedding.site i) (embedding.site j))) at measured
  rw [if_neg different, embedding.edges i j hij.ne] at measured
  simpa only [label, min_eq_left hij.le, max_eq_right hij.le] using measured

/-- Numbering a physical subset preserves its membership in the original ambient set. -/
theorem encode_subset {A B : Finset Plane} {n k : Nat}
    (sub : B ⊆ A) (cardB : B.card = n) (positive : 0 < k)
    (few : (B.offDiag.image (fun t => dist t.1 t.2)).card ≤ k) :
    ∃ c : Colouring n k, Contains A c := by
  classical
  obtain ⟨p, x, c, hx, edges, _⟩ :=
    Erdos132.PaletteEncoding.exists_encoding B cardB positive few
  refine ⟨c, (fun i => (p i).val), x,
    Subtype.val_injective.comp p.injective, hx, ?_, edges⟩
  intro i
  exact sub (p i).property

/-- Catalogue coverage and ambient extension obstructions exclude the original
physical subset. The obstruction may depend on the entire enclosing set. -/
theorem excludes_subset {A B : Finset Plane} {n k : Nat}
    {ι : Type*} {sizes colors : ι → Nat}
    (models : (i : ι) → Colouring (sizes i) (colors i))
    (coverage : ∀ c : Colouring n k, Realizable c →
      ∃ i : ι, Nonempty (Embedding (models i) c))
    (excluded : ∀ i : ι, ¬ Contains A (models i))
    (sub : B ⊆ A) (cardB : B.card = n) (positive : 0 < k)
    (few : (B.offDiag.image (fun t => dist t.1 t.2)).card ≤ k) : False := by
  obtain ⟨c, actual⟩ := encode_subset sub cardB positive few
  obtain ⟨i, ⟨embedding⟩⟩ := coverage c (realizable actual)
  exact excluded i (restrict embedding actual)

end Erdos132.PhysicalCatalogueTransport

#print axioms Erdos132.PhysicalCatalogueTransport.realizable
#print axioms Erdos132.PhysicalCatalogueTransport.monotone
#print axioms Erdos132.PhysicalCatalogueTransport.restrict
#print axioms Erdos132.PhysicalCatalogueTransport.encode_subset
#print axioms Erdos132.PhysicalCatalogueTransport.excludes_subset
