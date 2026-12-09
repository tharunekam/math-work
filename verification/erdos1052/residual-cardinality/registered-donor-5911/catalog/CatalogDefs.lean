import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic

namespace CatalogModel

/-- Enumerate candidate primes whose successors divide the current coefficient. -/
def supportCatalogHeads (B lower : ℕ) : List ℕ :=
  (List.range' lower (B-lower)).filter fun p => decide (p.Prime ∧ p+1 ∣ B)

/-- Each entry records the terminal coefficient and the sorted support producing it.
The empty extension is available at every step. -/
def supportCatalog : ℕ → ℕ → ℕ → List (ℕ × List ℕ)
  | 0, B, _ => [(B, [])]
  | k+1, B, lower => (B, []) :: (supportCatalogHeads B lower).flatMap fun p =>
    (supportCatalog k (B/(p+1)*p) (p+1)).map fun z => (z.1, p :: z.2)

end CatalogModel
