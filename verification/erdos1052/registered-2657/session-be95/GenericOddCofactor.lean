module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.MinMax
import Init.RCases
import Init.Omega
public section

namespace GenericOddCofactor

theorem boundSmall (q m k : Nat) (hsmall : k ≤ 1) (hk : m / 2 = q * k) (hm : m % 4 = 2) : m ≤ q * 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · rw [Nat.mul_zero] at hk
    omega
  · have ho : k = 1 := by omega
    rw [ho,Nat.mul_one] at hk
    omega

theorem removeFactor {a b m k : Nat} (hk : m = a * k) (hex : ¬ a * b ∣ m) : ¬ b ∣ k := by
  intro hh
  apply hex
  rw [hk]
  exact Nat.mul_dvd_mul_left _ hh

theorem bounded (a b : Nat) {admissible : Nat → Prop}
    (obstruction : ∀ m, admissible m → m % 4 = 2 → (¬ a ^ 2 ∣ m / 2) ∧ (¬ a * b ∣ m / 2))
    (properBound : ∃ A : Nat, ∀ m, admissible m → m % 4 = 2 →
        ∀ k, m / 2 = a * k → 1 < k → ¬ a ∣ k → ¬ b ∣ k → m ≤ A) :
    ∃ B : Nat, ∀ m, admissible m → m % 4 = 2 → a ∣ m / 2 → m ≤ B := by
  obtain ⟨A, ha⟩ := properBound
  refine ⟨max A (a*2), ?_⟩
  intro m hm hmod hd
  obtain ⟨k, hk⟩ := hd
  rcases Nat.lt_or_ge 1 k with hlarge | hsmall
  · obtain ⟨hsquare,hmixed⟩ := obstruction m hm hmod
    rw [Nat.pow_succ,Nat.pow_one] at hsquare
    exact Nat.le_trans (ha m hm hmod k hk hlarge (removeFactor hk hsquare) (removeFactor hk hmixed)) (Nat.le_max_left _ _)
  · exact Nat.le_trans (boundSmall _ _ _ hsmall hk hmod) (Nat.le_max_right _ _)

end GenericOddCofactor
#print axioms GenericOddCofactor.bounded
