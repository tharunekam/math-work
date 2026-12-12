import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4
import DonorThreeFirst7759

/-!
# Independent exact registered donor slice

Session sess-20261211-2243-7759.
Parent: reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean
Original blob: f7e1afa1db209db34aa8dbc480226de513d3d223.

The definition below copies the entire original H2 telescope and conclusion,
substituting only q = 3 and j = 1. Trivial premises, all let-bound quantities,
the complete refined window, and every condition on the finite set remain.
The first example checks this definition against the genuinely imported H2.
The second checks the claimed specialized theorem at precisely that type.

This signature source awaits compilation in the pinned genuine-import job.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DonorThreeFirstSignatures7759

def Slice : Prop :=
  ∀ k k₀ : ℕ, ∀ T : Finset ℕ, (3 : ℕ).Prime → (3 : ℕ) ≠ 2 → 2 ≤ k → (3 : ℕ) ^ k ≠ 9 →
    (3 : ℕ) ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ (3 : ℕ)) →
    (ordCompl[2] (1 + (3 : ℕ) ^ k)).primeFactors.erase (3 : ℕ) ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase (3 : ℕ) ⊆ T) →
    2 ≤ k₀ → 1 ≤ (1 : ℕ) → 2 ^ (k₀ - 1) < (3 : ℕ) ^ (1 : ℕ) →
    (3 : ℕ) ^ (1 : ℕ) * ((1 + (3 : ℕ) ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * (3 : ℕ) ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod (3 : ℕ))) →
    let d := orderOf (2 : ZMod (3 : ℕ)) / 2
    let v₀ := (2 ^ d + 1).factorization (3 : ℕ)
    let D₀ := ordCompl[(3 : ℕ)] (2 ^ d + 1)
    v₀ ≤ (1 : ℕ) → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    ((3 : ℕ) : ℚ) ^ (1 : ℕ) / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ (3 : ℕ) ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min ((((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1)) ^ ((1 : ℕ) - v₀))
          (if (3 : ℕ) % 3 = 2 ∧ 5 ≤ (3 : ℕ) then (((2 * ((3 : ℕ) : ℚ)) / (2 * ((3 : ℕ) : ℚ) - 1)) ^ ((1 : ℕ) - v₀))
           else if (3 : ℕ) % 3 = 1 ∧ 7 ≤ (3 : ℕ) ∧ 2 ≤ (1 : ℕ) - v₀ then
             (((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1)) * ((4 * ((3 : ℕ) : ℚ)) / (4 * ((3 : ℕ) : ℚ) - 1)) *
               ((((min (32 * (3 : ℕ) - 1) (2 * (3 : ℕ) ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * (3 : ℕ) - 1) (2 * (3 : ℕ) ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ ((1 : ℕ) - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 ((1 : ℕ) - v₀), (((3 : ℕ) : ℚ) ^ t / (((3 : ℕ) : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ (3 : ℕ) ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization (3 : ℕ) ≤ (1 : ℕ) ∧
      Squarefree (ordCompl[(3 : ℕ)] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ (3 : ℕ) ∧ p ∉ T) ∧
        ordCompl[(3 : ℕ)] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * (3 : ℕ) ^ (1 : ℕ) * ∏ p ∈ S', p}.Finite

example (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H2) : Slice := by
  intro k k₀ T
  exact h (3 : ℕ) k k₀ (1 : ℕ) T

example : Slice := DonorThreeFirst7759.registered_slice

end DonorThreeFirstSignatures7759

