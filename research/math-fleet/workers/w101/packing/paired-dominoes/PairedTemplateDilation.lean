import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

namespace MO314229.PairedTemplates

/-- A bounded catalogue of nontrivial domino inventories cannot cover every scale of a
sufficiently long prefix by integer dilation, even if overlaps between copies are allowed. -/
theorem no_cover_by_dilations {B M : ℕ} (hB : 0 < B) (hM : 2 * B ≤ M)
    (catalogue : Finset (Finset ℕ))
    (bounded : ∀ T ∈ catalogue, ∀ k ∈ T, k ≤ B)
    (nontrivial : ∀ T ∈ catalogue, ∃ k ∈ T, 2 ≤ k) :
    ¬ (∀ i ∈ Finset.Icc 1 M, ∃ T ∈ catalogue, ∃ d : ℕ,
        (∀ j ∈ T, d * j ≤ M) ∧ ∃ k ∈ T, d * k = i) := by
  obtain ⟨p, prime, lower, upper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega)
  intro cover
  have member : p ∈ Finset.Icc 1 M :=
    Finset.mem_Icc.mpr ⟨prime.one_le, by omega⟩
  obtain ⟨T, hT, d, fit, k, hk, product⟩ := cover p member
  have divisor : d ∣ p := ⟨k, product.symm⟩
  rcases prime.eq_one_or_self_of_dvd d divisor with unit | entire
  · subst d
    have small := bounded T hT k hk
    simp at product
    omega
  · obtain ⟨j, hj, two⟩ := nontrivial T hT
    have within := fit j hj
    have twice : 2 * d ≤ d * j := by
      simpa only [Nat.mul_comm d 2] using Nat.mul_le_mul_left d two
    omega

end MO314229.PairedTemplates

#print axioms MO314229.PairedTemplates.no_cover_by_dilations
