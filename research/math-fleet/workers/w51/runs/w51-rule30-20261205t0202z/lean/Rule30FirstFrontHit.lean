import Rule30FrontRadii

/-! Equal starting centers diverge at exactly the western discrepancy radius when the first eastern discrepancy is farther away. -/

namespace W51.TwoFronts

/-- Equality of a radius-n interval at two starting ages determines its
center exactly n ticks later. -/
theorem full_interval (T U n : ℕ) (i : ℤ)
    (same : ∀ j : ℤ, i - (n : ℤ) ≤ j → j ≤ i + (n : ℤ) →
      Rule30.state T j = Rule30.state U j) :
    Rule30.state (T+n) i = Rule30.state (U+n) i := by
  induction n generalizing i with
  | zero => exact same i (by omega) (by omega)
  | succ n ih =>
    change xor (Rule30.state (T+n) (i-1)) (Rule30.state (T+n) i || Rule30.state (T+n) (i+1)) =
      xor (Rule30.state (U+n) (i-1)) (Rule30.state (U+n) i || Rule30.state (U+n) (i+1))
    rw [ih (i-1) (fun j h1 h2 => same j (by omega) (by omega)),
      ih i (fun j h1 h2 => same j (by omega) (by omega)),
      ih (i+1) (fun j h1 h2 => same j (by omega) (by omega))]

/-- For equal starting centers, if the western discrepancy is closer,
the centers agree at *every* earlier tick and split at exactly the
western radius. -/
theorem first_center_hit_of_strict_radii (T U e w : ℕ)
    (initial : Rule30.centerColumn T = Rule30.centerColumn U)
    (east : FirstEast T U e) (west : FirstWest T U w) (order : w < e) :
    (∀ k < w, Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k)) ∧
    Rule30.centerColumn (T+w) ≠ Rule30.centerColumn (U+w) := by
  have before (k : ℕ) (hk : k < w) : Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) := by
    apply full_interval T U k 0
    intro j low high
    cases j with
    | ofNat j =>
      cases j with
      | zero => exact initial
      | succ j =>
        change (j : ℤ) + 1 ≤ 0 + (k : ℤ) at high
        exact east.2.2 (j+1) (by omega) (by omega)
    | negSucc j => exact west.2.2 (j+1) (by omega) (by omega)
  obtain ⟨k,hk,bad⟩ := strict_radii_force_center T U e w east west order
  have last : k = w := by
    by_contra neq
    exact bad (before k (by omega))
  exact ⟨before, last ▸ bad⟩

end W51.TwoFronts
