import ReverseBeyondEndpoint
import Init.Data.Order.Ord

namespace TableauFleet

/-- Recover the actual HC minimum-key comparison from geometric
separation on the two sides of the marked endpoint. -/
theorem hcPriority_of_sides {s : Finset Cell} {t : HCGrid} {p a b : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n a = some xs)
    (hy : hcBackPath s t p k b = some ys)
    (upper : b.1 < a.1 → ∃ z ∈ xs, b.2 < z.2 ∧ z.1 ≤ b.1)
    (lower : a.1 < b.1 → ∀ z ∈ ys, z.1 ≤ a.1 → z.2 ≤ a.2)
    (equal : a.1 = b.1 → xs=ys) :
    compare (hcPathKey xs) (hcPathKey ys) ≠ .gt := by
  intro gt
  have swap := Std.OrientedOrd.eq_swap (a := hcPathKey ys) (b := hcPathKey xs)
  rw [gt] at swap
  have rev : compare (hcPathKey ys) (hcPathKey xs) ≠ .gt := by simp [swap]
  rcases lt_trichotomy a.1 b.1 with ab | same | ba
  · obtain ⟨z,hz,east,above⟩ := hcEarlier_path_east hy hx rev ab
    have := lower ab z hz above
    omega
  · rw [equal same,Std.ReflOrd.compare_self] at gt
    contradiction
  · obtain ⟨z,hz,east,above⟩ := upper ba
    have := hcOther_beyond_endpoint hy hx rev hz east
    omega

end TableauFleet
