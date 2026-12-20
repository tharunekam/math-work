import FormalConjectures.ErdosProblems.«687»
import PhaseVisibility

/-! Connect finite phase visibility to the registered Erdős 687 covering function. -/

namespace W388.PhaseVisibility

theorem green_iff_covered (X K : ℕ) :
    Green46.IsCoveredByResidues X K ↔ Covered (fun q => q ≤ X ∧ q.Prime) K := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro j hj hjK
    obtain ⟨q, hq, prime, hit⟩ := hb j (Finset.mem_Icc.2 ⟨hj, hjK⟩)
    exact ⟨q, ⟨hq, prime⟩, hit⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 hj
    obtain ⟨q, ⟨hq, prime⟩, hit⟩ := hb j lo hi
    exact ⟨q, hq, prime, hit⟩

theorem uncovered_iff_Y_lt (X K : ℕ) :
    (¬ Green46.IsCoveredByResidues X K) ↔ Erdos687.Y X < K := by
  let S := {n : ℕ | Green46.IsCoveredByResidues X n}
  have emptyCover : Green46.IsCoveredByResidues X 0 := by
    refine ⟨fun _ => 0, ?_⟩
    intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.1 hj
    omega
  have nonempty : S.Nonempty := ⟨0, emptyCover⟩
  have bounded : BddAbove S := ⟨primorial X, fun n hn =>
    (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  change (¬ K ∈ S) ↔ sSup S < K
  constructor
  · intro fails
    have hK : 0 < K := by
      cases K with
      | zero => exact (fails emptyCover).elim
      | succ k => exact Nat.zero_lt_succ k
    have bound : sSup S ≤ K - 1 := by
      apply csSup_le nonempty
      intro n hn
      by_contra h
      obtain ⟨b, hb⟩ := hn
      apply fails
      refine ⟨b, ?_⟩
      intro j hj
      obtain ⟨jlo, jhi⟩ := Finset.mem_Icc.1 hj
      exact hb j (Finset.mem_Icc.2 ⟨jlo, by omega⟩)
    omega
  · intro lt h
    exact (Nat.not_le_of_lt lt) (le_csSup bounded h)

theorem fresh_prime_threshold (X H : ℕ) {p : ℕ} (prime : p.Prime) (fresh : X < p) :
    Visible (fun q => q ≤ X ∧ q.Prime) p H ↔ p * (Erdos687.Y X + 1) ≤ H := by
  have co : ∀ q, q ≤ X ∧ q.Prime → p.Coprime q := by
    intro q hq
    exact (Nat.coprime_primes prime hq.2).2 (ne_of_gt (hq.1.trans_lt fresh))
  rw [visible_iff_quotient _ prime.pos co, ← green_iff_covered, uncovered_iff_Y_lt]
  change Erdos687.Y X + 1 ≤ H / p ↔ _
  simpa only [Nat.mul_comm (Erdos687.Y X + 1) p] using
    (Nat.le_div_iff_mul_le (x := Erdos687.Y X + 1) (y := H) prime.pos)

end W388.PhaseVisibility

#print axioms W388.PhaseVisibility.green_iff_covered
#print axioms W388.PhaseVisibility.uncovered_iff_Y_lt
#print axioms W388.PhaseVisibility.fresh_prime_threshold
