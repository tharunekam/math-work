module
public import CanonicalMasks
public import CanonicalTable
public import CoverageCatalogue
public import CoverageRooted
public section
namespace Erdos132.Coverage.CanonicalScope
open CanonicalRestriction CanonicalMasks CanonicalTable Catalogue

/-- The ten old-site colours in exactly the order used to index the finite mask table. -/
@[expose] def base (n code : Nat) (s : Fin 5 → Fin n) : List Colour :=
  let old := fun (i j : Fin 5) => packed n code (lower (s i) (s j)) (upper (s i) (s j))
  [old 0 1, old 0 2, old 0 3, old 0 4, old 1 2, old 1 3, old 1 4, old 2 3, old 2 4, old 3 4]

@[expose] def Safe (n code : Nat) (f : Fin n → Colour) : Prop :=
  ∀ (s : Fin 5 → Fin n), (∀ i j, s i = s j → i = j) →
    permits table (base n code s) (List.ofFn (f ∘ s)) = true

@[expose] def Step (n code low high : Nat) : Prop :=
  ∀ f : Fin n → Colour, Safe n code f →
    ∃ (j : Id) (w : Nat), low ≤ j.val ∧ j.val ≤ high ∧ sites j = n+1 ∧
      RootValid (n+1) n code (encodeRow n f) (codes j) w

end Erdos132.Coverage.CanonicalScope
