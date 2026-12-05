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

end Erdos66Certificates

#print axioms Erdos66Certificates.erdos66_of_unbounded_certificates
