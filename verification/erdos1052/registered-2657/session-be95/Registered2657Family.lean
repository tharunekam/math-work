module
prelude
public import GenericOddCofactor
import Init.RCases

public section

namespace Registered2657Family

/-- Any interpretation of the original unchanged family predicates and valuation maps
admits the registered reduction. The input argument order matches the catalog entries. -/
theorem reduce
    (U prime member : Nat → Prop) (unique : Nat → Nat → Prop)
    (fact : Nat → Nat → Nat) (val : Nat → Nat)
    (h1 : ∀ n, U n → ∀ z, prime z → member z → unique n z →
      val n % 4 = 2 → (¬ 2657 ^ 2 ∣ val n / 2) ∧ (¬ 2657 * 3761 ∣ val n / 2))
    (h2 : ∃ A, ∀ n, U n → ∀ z, prime z → member z → unique n z →
      fact n z % 32 = 0 → val n % 20 ≠ 10 → val n % 28 ≠ 14 → val n % 4 = 2 →
      ∀ k, val n / 2 = 2657 * k → 1 < k → ¬ 2657 ∣ k → ¬ 3761 ∣ k → val n ≤ A) :
    ∃ B, ∀ n, U n → ∀ z, prime z → member z → unique n z →
      fact n z % 32 = 0 → val n % 20 ≠ 10 → val n % 28 ≠ 14 → val n % 4 = 2 →
      2657 ∣ val n / 2 → val n ≤ B := by
  let admissible := fun m => ∃ n z, val n = m ∧ U n ∧ prime z ∧ member z ∧ unique n z ∧
    fact n z % 32 = 0 ∧ val n % 20 ≠ 10 ∧ val n % 28 ≠ 14
  obtain ⟨A, hA⟩ := h2
  have hx : ∀ m, admissible m → m % 4 = 2 →
      (¬ 2657 ^ 2 ∣ m / 2) ∧ (¬ 2657 * 3761 ∣ m / 2) := by
    intro m ha hm
    obtain ⟨n,z,rfl,hn,hz,hmz,hu,_⟩ := ha
    exact h1 n hn z hz hmz hu hm
  have hy : ∀ m, admissible m → m % 4 = 2 →
      ∀ k, m / 2 = 2657 * k → 1 < k → ¬ 2657 ∣ k → ¬ 3761 ∣ k → m ≤ A := by
    intro m ha hm
    obtain ⟨n,z,rfl,hn,hz,hmz,hu,h32,h20,h28⟩ := ha
    exact hA n hn z hz hmz hu h32 h20 h28 hm
  obtain ⟨B,hB⟩ := GenericOddCofactor.bounded 2657 3761 hx ⟨A,hy⟩
  refine ⟨B, ?_⟩
  intro n hn z hz hmz hu h32 h20 h28 hm hd
  exact hB _ ⟨n,z,rfl,hn,hz,hmz,hu,h32,h20,h28⟩ hm hd

end Registered2657Family
#print axioms Registered2657Family.reduce
