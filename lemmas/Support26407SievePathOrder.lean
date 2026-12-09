prelude
import Support26407ChainStep

namespace Support26407SievePath
open Support26407ChainStep

private theorem largest_le (base : Nat) (f : Nat → Nat) (xs : List Nat) (u : Nat) :
    largest base f xs ≤ u ↔ base ≤ u ∧ ∀ x ∈ xs, f x ≤ u := by
  induction xs with
  | nil => simp [largest]
  | cons p ps ih =>
    simp only [largest,Nat.max_le,ih,List.forall_mem_cons]
    exact ⟨fun ⟨h,b,t⟩ => ⟨b,h,t⟩, fun ⟨b,h,t⟩ => ⟨h,b,t⟩⟩

/-- A search maximum depends only on the set of candidate multipliers. -/
theorem largest_congr (base : Nat) (f : Nat → Nat) {xs ys : List Nat}
    (same : ∀ k, k ∈ xs ↔ k ∈ ys) : largest base f xs = largest base f ys := by
  apply Nat.le_antisymm
  · obtain ⟨b,h⟩ := (largest_le base f ys _).mp (Nat.le_refl _)
    exact (largest_le ..).mpr ⟨b,fun k hk => h k ((same k).mp hk)⟩
  · obtain ⟨b,h⟩ := (largest_le base f xs _).mp (Nat.le_refl _)
    exact (largest_le ..).mpr ⟨b,fun k hk => h k ((same k).mpr hk)⟩

/-- Reordering or deduplicating the multiplier enumeration leaves the
entire recursive price unchanged. -/
theorem price_multipliers (c : Search) (xs : List Nat)
    (same : ∀ k, k ∈ xs ↔ k ∈ c.multipliers) (d : Nat) (s : Node) :
    price {c with multipliers := xs} d s = price c d s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    let alt := {c with multipliers := xs}
    have f : (fun k => if eligible alt s k then price alt d (next alt s k) else 0) =
        (fun k => if eligible c s k then price c d (next c s k) else 0) := by
      funext k
      change (if eligible c s k then price alt d (next c s k) else 0) = _
      rw [ih]
    change price alt (d+1) s = _
    simp only [price,f]
    rw [show alt.multipliers=xs from rfl,largest_congr _ _ same]

/-- The reference evaluator processes the sorted distinct candidate list. -/
def sortedSearch (c : Search) : Search :=
  {c with multipliers := c.multipliers.eraseDups.mergeSort}

theorem price_sorted (c : Search) (d : Nat) (s : Node) :
    price (sortedSearch c) d s = price c d s := by
  apply price_multipliers
  intro k
  simp only [List.mem_mergeSort,List.mem_eraseDups]

#print axioms price_sorted
#print axioms largest_congr
#print axioms price_multipliers
end Support26407SievePath
