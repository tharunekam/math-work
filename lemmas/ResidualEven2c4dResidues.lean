import ResidualEven2c4dLevels
import ResidualEven2c4dLevelSix

/-! Congruence obstructions for the even exponents of the stripped growth
condition. These bounds have no hypothesis on the size of the residual support. -/

namespace ResidualEven2c4d

private theorem odd_multiple_of_residue {a d : ℕ} (h : a % (2*d) = d) :
    ∃ u, Odd u ∧ a = d*u := by
  refine ⟨2*(a/(2*d))+1, ⟨a/(2*d), rfl⟩, ?_⟩
  have split := Nat.mod_add_div a (2*d)
  rw [h] at split
  calc
    a = d + (2*d)*(a/(2*d)) := split.symm
    _ = d*(2*(a/(2*d))+1) := by simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.add_comm]

/-- In modulus 128, 32, 64 and 96 are impossible for every q. -/
theorem Balance.no_middle_residues {a q b j : ℕ} {S : Finset ℕ} (B : Balance a q b j S) :
    a % 128 ≠ 32 ∧ a % 128 ≠ 64 ∧ a % 128 ≠ 96 := by
  have h₅ : a % 64 ≠ 32 := by
    intro e
    obtain ⟨u, hu, h⟩ := odd_multiple_of_residue (d := 32) e
    exact B.thirtytwo_impossible h hu
  have h₆ : a % 128 ≠ 64 := by
    intro e
    obtain ⟨u, hu, h⟩ := odd_multiple_of_residue (d := 64) e
    exact no_binary_level_six B h hu
  omega

/-- Away from 3, 11 and 43, every admissible exponent divisible by 4 is
already divisible by 128. -/
theorem Balance.high_dyadic_divisibility {a q b j : ℕ} {S : Finset ℕ}
    (B : Balance a q b j S) (h₃ : q ≠ 3) (h₁₁ : q ≠ 11) (h₄₃ : q ≠ 43)
    (h₄ : 4 ∣ a) : 128 ∣ a := by
  have n₄ : a % 8 ≠ 4 := by
    intro e
    obtain ⟨u, hu, h⟩ := odd_multiple_of_residue (d := 4) e
    exact h₃ (B.four_forces_three h hu)
  have n₈ : a % 16 ≠ 8 := by
    intro e
    obtain ⟨u, hu, h⟩ := odd_multiple_of_residue (d := 8) e
    rcases B.eight_forces h hu with z | z | z
    · exact h₃ z
    · exact h₁₁ z
    · exact h₄₃ z
  have n₁₆ : a % 32 ≠ 16 := by
    intro e
    obtain ⟨u, hu, h⟩ := odd_multiple_of_residue (d := 16) e
    exact h₃ (B.sixteen_forces_three h hu)
  obtain ⟨n₃₂, n₆₄, n₉₆⟩ := B.no_middle_residues
  omega

end ResidualEven2c4d
