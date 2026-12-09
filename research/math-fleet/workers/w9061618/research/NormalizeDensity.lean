prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace DenseSidon

/-- A bound at exponent 2k absorbs its multiplicative constant and gives
constant one at exponent k. The lower bounds hold on exactly the same profile. -/
theorem remove_constant (D : Nat → Nat)
    (bounds : ∀ j, 2 < j → ∃ C T : Nat, ∀ N, T ≤ N →
      N ^ (j-2) ≤ C ^ (2*j) * D N ^ (2*j)) :
    ∀ k, 2 < k → ∃ T : Nat, ∀ N, T ≤ N → N ^ (k-2) ≤ D N ^ (2*k) := by
  intro k hk
  obtain ⟨C, T, hb⟩ := bounds (2*k) (by omega)
  refine ⟨max (max T 1) (C ^ (2*k)), ?_⟩
  intro N hN
  have ht : T ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hN
  have hp : 0 < N := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hN
  have hc : C ^ (2*k) ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have h := hb N ht
  let d := D N ^ (2*k)
  have l : N ^ (2*k-2) = N^2 * (N ^ (k-2))^2 := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have r : C ^ (2*(2*k)) * D N ^ (2*(2*k)) ≤ N^2 * d^2 := by
    have ex : 2*(2*k) = (2*k)*2 := by omega
    rw [ex,Nat.pow_mul C (2*k) 2,Nat.pow_mul (D N) (2*k) 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)
  rw [l] at h
  have bound := Nat.le_trans h r
  have sq : (N ^ (k-2))^2 ≤ d^2 :=
    Nat.le_of_mul_le_mul_left bound (Nat.pow_pos hp)
  exact Nat.le_of_not_gt (fun bad => (Nat.not_lt_of_ge sq) (Nat.pow_lt_pow_left bad (by decide)))

end DenseSidon
#print axioms DenseSidon.remove_constant
