prelude
import CoverPeriodicity

namespace A154258.SparseOrbit

/-- If both coordinate fibres are unions of at most k pairs of cyclic classes,
the first 3^k by 3^k square decides the relation throughout the quadrant.
The one-dimensional window principle can be supplied by any faithful character
construction. -/
theorem grid_cover_from_windows
    (window : ∀ (xs : List ClassPair), (∀ n, hitsAny xs n) ↔
      (∀ i < 3^xs.length, hitsAny xs i))
    (k : Nat) (P : Nat → Nat → Prop)
    (rows : ∀ t, ∃ xs : List ClassPair, xs.length ≤ k ∧ (∀ s, P s t ↔ hitsAny xs s))
    (cols : ∀ s, ∃ xs : List ClassPair, xs.length ≤ k ∧ (∀ t, P s t ↔ hitsAny xs t)) :
    (∀ s t, P s t) ↔ (∀ s < 3^k, ∀ t < 3^k, P s t) := by
  constructor
  · intro h s _ t _
    exact h s t
  · intro finite
    have rows_done (t : Nat) (ht : t < 3^k) (s : Nat) : P s t := by
      obtain ⟨xs, hl, he⟩ := rows t
      have bound : 3^xs.length ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) hl
      have all := (window xs).mpr (fun i hi => (he i).mp (finite i (Nat.lt_of_lt_of_le hi bound) t ht))
      exact (he s).mpr (all s)
    intro s t
    obtain ⟨xs, hl, he⟩ := cols s
    have bound : 3^xs.length ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    have all := (window xs).mpr (fun i hi => (he i).mp (rows_done i (Nat.lt_of_lt_of_le hi bound) s))
    exact (he t).mpr (all t)

#print axioms grid_cover_from_windows

end A154258.SparseOrbit
