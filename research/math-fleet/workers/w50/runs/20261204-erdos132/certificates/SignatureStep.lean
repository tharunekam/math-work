module
public import SignatureRows
public import CoverageRooted
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.SignatureStep

open Erdos132.Coverage.Catalogue Erdos132.Coverage.SignatureRows

abbrev target (w : Nat) : Id := Batch.pick (by decide : 0 < 5525) w

@[expose] def good (n parent lo hi : Nat) (item : Nat × Nat) : Bool :=
  let j := target item.2
  decide (lo ≤ j.val ∧ j.val ≤ hi ∧ sites j = n + 1 ∧
    RootValid (n+1) n parent item.1 (codes j) item.2)

/-- Reuse one checked survivor map after the numerical profile test selects a row. -/
theorem sound {n parent lo hi : Nat} (items : List (Nat × Nat))
    (verified : items.all (good n parent lo hi) = true) {row : Nat}
    (inside : row ∈ items.map Prod.fst) :
    ∃ (j : Id) (w : Nat), lo ≤ j.val ∧ j.val ≤ hi ∧ sites j = n+1 ∧
      RootValid (n+1) n parent row (codes j) w := by
  obtain ⟨item, mem, eq⟩ := List.mem_map.mp inside
  have raw := List.all_eq_true.mp verified item mem
  have h := of_decide_eq_true (show decide (lo ≤ (target item.2).val ∧
      (target item.2).val ≤ hi ∧ sites (target item.2) = n+1 ∧
      RootValid (n+1) n parent item.1 (codes (target item.2)) item.2) = true from raw)
  exact ⟨target item.2, item.2, eq ▸ h⟩

end Erdos132.Coverage.SignatureStep
#print axioms Erdos132.Coverage.SignatureStep.sound
