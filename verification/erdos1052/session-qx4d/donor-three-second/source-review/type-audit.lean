import DonorThreeSecondApplicationQx4d

/-!
Independent literal expected-signature audit.
Session: sess-20261214-0559-qx4d.
The expected telescope below is restated from canonical R4.H2 at
c73ac2880df97f53198524ada47b44565d33a98e (blob
f7e1afa1db209db34aa8dbc480226de513d3d223), specializing only q = 3 and j = 2.
No support, exponent, closure, or valuation hypothesis is added or removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#check (
  DonorThreeSecondApplicationQx4d.registered_slice :
  ∀ k k₀ : ℕ, ∀ T : Finset ℕ, Nat.Prime 3 → 3 ≠ 2 → 2 ≤ k → 3 ^ k ≠ 9 →
    3 ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (ordCompl[2] (1 + 3 ^ k)).primeFactors.erase 3 ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase 3 ⊆ T) →
    2 ≤ k₀ → 1 ≤ 2 → 2 ^ (k₀ - 1) < 3 ^ 2 →
    3 ^ 2 * ((1 + 3 ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * 3 ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod 3)) →
    let d := orderOf (2 : ZMod 3) / 2
    let v₀ := (2 ^ d + 1).factorization 3
    let D₀ := ordCompl[3] (2 ^ d + 1)
    v₀ ≤ 2 → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    (3 : ℚ) ^ 2 / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ 3 ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((3 : ℚ) / ((3 : ℚ) - 1)) ^ (2 - v₀))
          (if 3 % 3 = 2 ∧ 5 ≤ 3 then (((2 * (3 : ℚ)) / (2 * (3 : ℚ) - 1)) ^ (2 - v₀))
           else if 3 % 3 = 1 ∧ 7 ≤ 3 ∧ 2 ≤ 2 - v₀ then
             ((3 : ℚ) / ((3 : ℚ) - 1)) * ((4 * (3 : ℚ)) / (4 * (3 : ℚ) - 1)) *
               ((((min (32 * 3 - 1) (2 * 3 ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * 3 - 1) (2 * 3 ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (2 - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (2 - v₀), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ 3 ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization 3 ≤ 2 ∧
      Squarefree (ordCompl[3] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ T) ∧
        ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ 2 * ∏ p ∈ S', p}.Finite
)

#print axioms DonorThreeSecondApplicationQx4d.registered_slice
