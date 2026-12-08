import BinarySmallResidues

namespace BinaryResidualCofactorGap

theorem cofactor_eq_one_or_ge_131 {k : ℕ} (hk : 0 < k)
    (large : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r) : k = 1 ∨ 131 ≤ k := by
  by_cases unit : k = 1
  · exact Or.inl unit
  right
  let r := k.minFac
  have prime : r.Prime := Nat.minFac_prime unit
  have lower : 127 < r := large r prime (Nat.minFac_dvd k)
  have endpoint : 131 ≤ r := by
    by_contra! smaller
    have choices : r = 128 ∨ r = 129 ∨ r = 130 := by omega
    rcases choices with e | e | e <;> rw [e] at prime <;> norm_num at prime
  exact endpoint.trans (Nat.le_of_dvd hk (Nat.minFac_dvd k))

theorem binary_gap {a p k : ℕ} (ha : a = 2 * (p * k)) (hk : 0 < k)
    (large : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r) :
    a = 2 * p ∨ 2 * (p * 131) ≤ a := by
  rcases cofactor_eq_one_or_ge_131 hk large with e | h
  · left
    simpa [e] using ha
  · right
    rw [ha]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h)

end BinaryResidualCofactorGap

namespace BinaryResidualCofactorGap

theorem residual_binary_gap {n m p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : p = 2657 ∨ p = 3761) (hm : m = p*k) :
    padicValNat 2 n = 2*p ∨ 2*(p*131) ≤ padicValNat 2 n := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have hk : 0 < k := by
    by_contra! hz
    have zero : k = 0 := by omega
    simp [zero] at hm
    obtain ⟨x, hx⟩ := om
    omega
  apply binary_gap (k := k) (by simpa [hm] using binary) hk
  intro r pr dv
  exact BinarySmallResidues.cofactor_prime_gt_127 h only hb om hp hm pr dv

end BinaryResidualCofactorGap
