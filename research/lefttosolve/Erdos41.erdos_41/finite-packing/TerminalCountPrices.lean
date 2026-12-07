module
prelude
public import Init.Data.Nat.Lemmas
public import Init.RCases

@[expose] public section
namespace Erdos41.TerminalCountPrices

/-- One low endpoint gives all weaker rational prices on their final
subintervals, simultaneously. The denominator-cleared endpoint test also
applies when a threshold sits exactly on the boundary. -/
theorem at_endpoint (count : Nat → Nat) (mono : ∀ i j, i ≤ j → count i ≤ count j)
    (p q N : Nat) (low : p * (count N)^3 < q * N)
    (h d T : Nat) (hpos : 0 < h) (before : T ≤ N)
    (after : h * (q * N) ≤ p * (d * T)) : h * (count T)^3 < d * T := by
  have raw := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_left (mono T N before) 3)) low
  have scaled := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left raw hpos) after
  rw [Nat.mul_left_comm h p] at scaled
  apply Nat.lt_of_not_ge
  intro rev
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left p rev) scaled

/-- The same cofinal endpoints work for every rational threshold. -/
theorem cofinal (count : Nat → Nat) (mono : ∀ i j, i ≤ j → count i ≤ count j)
    (p q : Nat) (low : ∀ n, ∃ N, n ≤ N ∧ p * (count N)^3 < q * N) (n : Nat) :
    ∃ N, n ≤ N ∧ ∀ h d T, 0 < h → T ≤ N → h * (q * N) ≤ p * (d * T) →
      h * (count T)^3 < d * T := by
  obtain ⟨N, late, e⟩ := low n
  exact ⟨N, late, at_endpoint count mono p q N e⟩

end Erdos41.TerminalCountPrices
#print axioms Erdos41.TerminalCountPrices.at_endpoint
#print axioms Erdos41.TerminalCountPrices.cofinal
