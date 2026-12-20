prelude
import NormalizeDensity

namespace DenseSidon

/-- For a nondecreasing counting function, bounds along powers of two suffice.
All exponents use the same function and constant one is recovered at the end. -/
theorem all_cutoffs_of_dyadic (D : Nat → Nat)
    (mono : ∀ a b, a ≤ b → D a ≤ D b)
    (bounds : ∀ k, 2 < k → ∃ J : Nat, ∀ j, J ≤ j →
      (2 ^ j) ^ (k-2) ≤ D (2 ^ j) ^ (2*k)) :
    ∀ k, 2 < k → ∃ T : Nat, ∀ N, T ≤ N → N ^ (k-2) ≤ D N ^ (2*k) := by
  apply remove_constant D
  intro k hk
  obtain ⟨J,hJ⟩ := bounds k hk
  refine ⟨2, 2^J, ?_⟩
  intro N hN
  have hp : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hN
  let j := N.log2
  have jlarge : J ≤ j := (Nat.le_log2 (Nat.ne_zero_of_lt hp)).mpr hN
  have down : 2^j ≤ N := Nat.log2_self_le (Nat.ne_zero_of_lt hp)
  have up : N ≤ 2 * 2^j := by
    have hx := Nat.le_of_lt (Nat.lt_log2_self (n := N))
    simpa only [j,Nat.pow_succ,Nat.mul_comm] using hx
  have density := Nat.le_trans (hJ j jlarge) (Nat.pow_le_pow_left (mono _ _ down) (2*k))
  calc
    N ^ (k-2) ≤ (2 * 2^j) ^ (k-2) := Nat.pow_le_pow_left up _
    _ = 2^(k-2) * (2^j)^(k-2) := Nat.mul_pow _ _ _
    _ ≤ 2^(2*k) * D N^(2*k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) density

end DenseSidon
#print axioms DenseSidon.all_cutoffs_of_dyadic
