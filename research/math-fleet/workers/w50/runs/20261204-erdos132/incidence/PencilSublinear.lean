module
prelude
public import Init.Data.Nat.Lemmas
public section

namespace PinnedPencils.Asymptotic

/-- If n is bounded by a multiple of its distance count left fixed by
bounding rarity, a sublinear distance spectrum forces unbounded rarity.
The hypothesis on s is the quantified natural-number form of s(n)=o(n). -/
theorem rare_tends_to_infinity
    (s r : Nat → Nat)
    (upper : ∀ n, n ≤ 5 + (s n + 1) * (32 * (r n + 2)^2))
    (sublinear : ∀ c : Nat, ∃ N, ∀ n, N ≤ n → 5 + (s n + 1) * c < n) :
    ∀ M : Nat, ∃ N, ∀ n, N ≤ n → M ≤ r n :=
  fun M => (sublinear (32 * (M + 2)^2)).elim fun N hn =>
    ⟨N, fun n hnN => Nat.le_of_not_lt fun hr =>
      let hsq := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_of_lt hr) 2) 2
      let hprod := Nat.mul_le_mul_left (s n + 1) (Nat.mul_le_mul_left 32 hsq)
      (Nat.not_lt_of_ge (Nat.le_trans (upper n) (Nat.add_le_add_left hprod 5))) (hn n hnN)⟩

/-- A uniform bound on both the rare lengths and the frequent long pinned
lengths forbids arbitrarily large configurations. -/
theorem bounded_pins
    {n r h R H : Nat} (rare : r ≤ R) (pinned : h ≤ H)
    (upper : n ≤ 5 + 8 * (r+h+1) * (r+2) * (4*r+5)) :
    n ≤ 5 + 8 * (R+H+1) * (R+2) * (4*R+5) := by
  have radii := Nat.add_le_add_right (Nat.add_le_add rare pinned) 1
  have ranks := Nat.add_le_add_right rare 2
  have factor := Nat.add_le_add_right (Nat.mul_le_mul_left 4 rare) 5
  exact Nat.le_trans upper (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 radii) ranks) factor) 5)

end PinnedPencils.Asymptotic

#print axioms PinnedPencils.Asymptotic.rare_tends_to_infinity
#print axioms PinnedPencils.Asymptotic.bounded_pins
