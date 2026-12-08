import ReflectedGramSoundness

namespace Erdos132.SixColourFacets

open Erdos132.ReflectedPattern
open Erdos132.PlanarGram

/-- A true result for a generated page of integer identities excludes every
physical planar realization of every word on the page. -/
theorem impossible_of_page {rows : List (Nat × Nat × Certificate)}
    (verified : rows.all (fun t => checked t.1 t.2.1 t.2.2) = true)
    {n k : Nat} [NeZero n] [NeZero k] (palette : k ≤ 8) (s : Certificate)
    (listed : (n,k,s) ∈ rows) (p : Fin n → Plane) (x : Fin k → ℝ)
    (injective : Function.Injective x) (positive : ∀ c, 0 < x c)
    (observed : ∀ i j, i < j → sqDist (p i) (p j) = x (colour s.word i j)) : False :=
  excludes palette s (List.all_eq_true.mp verified (n,k,s) listed) p x
    injective (fun c => (positive c).ne') observed

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.impossible_of_page
