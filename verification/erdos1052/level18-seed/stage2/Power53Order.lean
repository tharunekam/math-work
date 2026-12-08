import SeedExponent

namespace Power53Order

/-- The exact power of two in 53^(2^j)-1 is 2^(j+2). -/
theorem dyadic_valuation (j : Nat) :
    ∃ t : Nat, 53^(2^j) = 1 + 2^(j+2)*(2*t+1) := by
  induction j with
  | zero => exact ⟨6, by decide⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 2^j*(2*t+1)^2, ?_⟩
    rw [Nat.pow_succ 2 j, Nat.pow_mul, ht]
    have scale : 2^(j+2) = 2^j*4 := by rw [Nat.pow_add]
    have scaleNext : 2^(j+1+2) = 2^j*8 := by rw [show j+1+2 = j+3 by omega, Nat.pow_add]
    rw [scaleNext, scale]
    grind

theorem half_residue (j : Nat) : 53^(2^j) % 2^(j+3) = 2^(j+2)+1 := by
  obtain ⟨t, ht⟩ := dyadic_valuation j
  let b := 2^(j+2)
  have lo : 1 < b := by
    dsimp [b]
    have pos : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    omega
  have mod_eq : 2^(j+3) = b*2 := Nat.pow_succ 2 _
  have rearrange : 1 + b*(2*t+1) = (b+1) + (b*2)*t := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
  rw [ht, mod_eq, rearrange, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem full_residue (j : Nat) : (53^(2^j))^2 % 2^(j+3) = 1 := by
  obtain ⟨t, ht⟩ := dyadic_valuation (j+1)
  have he : (53^(2^j))^2 = 53^(2^(j+1)) := by rw [Nat.pow_succ 2 j, Nat.pow_mul]
  rw [he, ht, show j+1+2 = j+3 by omega, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by
    have pos : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    omega)

theorem necessary_period {s : Nat} (j : Nat)
    (h : 2^(j+3) ∣ 53^s-1) : 2^(j+1) ∣ s := by
  have mpos : 1 < 2^(j+3) := by
    have pos : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    omega
  have apos : 0 < 53^s := Nat.pow_pos (by decide)
  have period : 53^s % 2^(j+3) = 1 := by
    obtain ⟨v, hv⟩ := h
    have eq : 53^s = 1+2^(j+3)*v := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt mpos]
  have half := half_residue j
  have pos : 0 < 2^(j+2) := Nat.pow_pos (by decide)
  exact SeedExponent.power_of_two_period mpos (by omega) (full_residue j) period

end Power53Order
