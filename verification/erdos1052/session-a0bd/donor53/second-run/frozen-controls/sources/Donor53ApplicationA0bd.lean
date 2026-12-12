import DonorBinary53A0bd
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-
The q = 53 specialization of the canonical Erdős 1052 R4.H2 donor branch.

Session: sess-20261211-2244-a0bd.
Canonical source: reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean,
Git blob f7e1afa1db209db34aa8dbc480226de513d3d223, at upstream
a158fdfcf8ef144ef4f1023e978ccc86233e8d9a.

The full original declaration is due to @lettucrisp, reusing @saientropy,
@adammcarter and @Dugongue. The donor balance obstruction retains session
5f75's attribution, and Binary26Supplier retains its original provenance.
Every inner set filter and every outer premise of H2 is preserved below,
with q replaced by 53. This proves a specialization, not the general H2 or
a registered upstream proof. No canonical reduction is imported or replaced.
-/

namespace Donor53ApplicationA0bd

/-- The entire canonical q = 53 admissible-exponent set is empty. Its original
cardinality, disjointness, order-complement and balance filters are retained. -/
theorem admissible_exponents_eq_empty (k₀ j : ℕ) (T : Finset ℕ) :
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ 53 ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization 53 ≤ j ∧
      Squarefree (ordCompl[53] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∉ T) ∧
        ordCompl[53] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 53 ^ j * ∏ p ∈ S', p} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  rcases ha with ⟨_, _, h53, _, _, _, S', _, _, hS', _, hbal⟩
  exact DonorBinary53A0bd.no_binary_donor_53 S'
    (fun p hp => (hS' p hp).1) hbal h53

/-- The exact expanded canonical R4.H2 statement specialized to q = 53.
All outer parameters, closure hypotheses, local lets and the complete rational
weight window remain present, although emptiness does not need them. -/
theorem canonical_H2_q53 :
  ∀ k k₀ j : ℕ, ∀ T : Finset ℕ, (53 : ℕ).Prime → 53 ≠ 2 → 2 ≤ k → 53 ^ k ≠ 9 →
    53 ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) →
    (ordCompl[2] (1 + 53 ^ k)).primeFactors.erase 53 ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase 53 ⊆ T) →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < 53 ^ j →
    53 ^ j * ((1 + 53 ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * 53 ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod 53)) →
    let d := orderOf (2 : ZMod 53) / 2
    let v₀ := (2 ^ d + 1).factorization 53
    let D₀ := ordCompl[53] (2 ^ d + 1)
    v₀ ≤ j → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    (53 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ 53 ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((53 : ℚ) / ((53 : ℚ) - 1)) ^ (j - v₀))
          (if 53 % 3 = 2 ∧ 5 ≤ 53 then (((2 * (53 : ℚ)) / (2 * (53 : ℚ) - 1)) ^ (j - v₀))
           else if 53 % 3 = 1 ∧ 7 ≤ 53 ∧ 2 ≤ j - v₀ then
             ((53 : ℚ) / ((53 : ℚ) - 1)) * ((4 * (53 : ℚ)) / (4 * (53 : ℚ) - 1)) *
               ((((min (32 * 53 - 1) (2 * 53 ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * 53 - 1) (2 * 53 ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (j - v₀), ((53 : ℚ) ^ t / ((53 : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ 53 ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization 53 ≤ j ∧
      Squarefree (ordCompl[53] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∉ T) ∧
        ordCompl[53] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 53 ^ j * ∏ p ∈ S', p}.Finite := by
  intro k k₀ j T _hq _hq2 _hk _hne9 _hclosed _hT _hTpr _hP0 _hTclosed
    _hk₀ _hj _hwindow _hidentity _heven
  dsimp only
  intro _hv₀ _hD₀ _hD₀T _hweight
  rw [admissible_exponents_eq_empty k₀ j T]
  exact Set.finite_empty

end Donor53ApplicationA0bd

