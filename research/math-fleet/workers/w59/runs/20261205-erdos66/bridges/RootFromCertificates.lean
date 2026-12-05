import FiniteCompactness
import DyadicEnvelope

/-! Unbounded finite witnesses imply the registered Erdős 66 theorem. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates

/-- A verified certificate at each horizon suffices, without consistency
between successive finite witnesses. -/
theorem erdos66_of_unbounded_certificates
    (cert : ∀ H : ℕ, ∃ S : Finset ℕ, S ⊆ range (H + 1) ∧
      ∀ n ≤ H, 64 ≤ n → dyadicRow n (sumRep (S : Set ℕ) n)) :
    type_of% @Erdos66.erdos_66 := by
  obtain ⟨A, hA⟩ := (all_rows_iff_finite_prefixes
    (fun n r => 64 ≤ n → dyadicRow n r)).2 cert
  exact erdos66_of_dyadic_rows A hA

/-- The search uses an exclusive upper endpoint. It suffices to produce
a certificate beyond each requested horizon; the finite sets may differ. -/
theorem erdos66_of_cofinal_search_witnesses
    (cert : ∀ N : ℕ, ∃ H ≥ N, ∃ S : Finset ℕ,
      ∀ n < H, 64 ≤ n → dyadicRow n (sumRep (S : Set ℕ) n)) :
    type_of% @Erdos66.erdos_66 := by
  apply erdos66_of_unbounded_certificates
  intro N
  obtain ⟨H, hHN, S, hS⟩ := cert (N + 1)
  let T := S.filter fun i => i ≤ N
  refine ⟨T, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  · intro n hn h64
    have heq : sumRep (T : Set ℕ) n = sumRep (S : Set ℕ) n := by
      apply row_local
      intro i hi
      change i ∈ T ↔ i ∈ S
      exact ⟨fun h => (Finset.mem_filter.mp h).1,
        fun h => Finset.mem_filter.mpr ⟨h, hi.trans hn⟩⟩
    rw [heq]
    exact hS n (by omega) h64

end Erdos66Certificates

#print axioms Erdos66Certificates.erdos66_of_unbounded_certificates

#print axioms Erdos66Certificates.erdos66_of_cofinal_search_witnesses
