import Init
import ModThreeElementary

/-! The common factor at an even dyadic level and the binary component
at an exponent congruent to six modulo twelve cannot both supply seven. -/

namespace EvenLevelSevenCollision

def common (j : Nat) := (53 ^ (2 ^ (2*j)) + 1) / 2

private theorem residue_even_level (j : Nat) : 53 ^ (2 ^ (2*j)) % 14 = 11 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+2 by omega, Nat.pow_add, Nat.pow_mul,
      Nat.pow_mod, ih]

theorem seven_common (j : Nat) : 7 ∣ common j + 1 := by
  have h := residue_even_level j
  unfold common
  omega

theorem thirteen_binary (i : Nat) : 13 ∣ 2 ^ (12*i+6) + 1 := by
  suffices h : 2 ^ (12*i+6) % 13 = 12 by omega
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 12*(i+1)+6 = (12*i+6)+12 by omega, Nat.pow_add,
      Nat.mul_mod, ih]

/-- If 49 does not divide n, the two ordinary components at 13 and
at the common factor of an even level cannot occur together. -/
theorem incompatible_components {n j : Nat} (square : ¬49 ∣ n) :
    ¬(common j + 1) * (13+1) ∣ 2*n := by
  intro hd
  obtain ⟨u,hu⟩ := seven_common j
  obtain ⟨v,hv⟩ := hd
  rw [hu] at hv
  apply square
  refine ⟨u*v, ?_⟩
  have rearrange : (7*u)*(13+1)*v = 2*(49*(u*v)) := by
    rw [Nat.mul_comm (7*u) (13+1), ← Nat.mul_assoc 14 7 u]
    rw [Nat.mul_assoc (14*7) u v, ← Nat.mul_assoc 2 49 (u*v)]
  omega

/-- When the binary exponent is six modulo twelve, the common factor
cannot be a prime divisor under the ordinary pair-component rule at 13. -/
theorem common_not_prime {n i j : Nat} (square : ¬49 ∣ n)
    (binary : 2^(12*i+6)+1 ∣ 2*n) (factor : common j ∣ n)
    (pair13 : ∀ p : Nat, ModThreeElementary.IsPrime p → p ∣ n →
      p ≠ 2 → p ≠ 13 → p ≠ 53 → 13 ∣ n → (p+1)*(13+1) ∣ 2*n) :
    ¬ModThreeElementary.IsPrime (common j) := by
  intro prime
  have h13 := Nat.dvd_trans (thirteen_binary i) binary
  have n13 : 13 ∣ n := by omega
  have power : 53^1 ≤ 53^(2^(2*j)) :=
    Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos _)
  have bound : 27 ≤ common j := by
    rw [Nat.pow_one] at power
    unfold common
    omega
  have seven := seven_common j
  exact incompatible_components square (pair13 _ prime factor
    (by omega) (by omega) (by omega) n13)

end EvenLevelSevenCollision
