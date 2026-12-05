import Unique
import AcceptedA263190Existence

/-!
The defining equation is from the registered A263190 statement credited to
@julianibarz. The existence witness is the accepted H1 proof by @fullstackzach.
-/

namespace A263190Fidelity

open OMA.S_oeis_a263190 (IsGF)

/-- There is a unique integer generating series satisfying the definition of A263190. -/
theorem existsUnique : ∃! A : PowerSeries ℤ, IsGF A := by
  obtain ⟨A, hA⟩ := (OMA.solution : ∃ A : PowerSeries ℤ, IsGF A)
  exact ⟨A, hA, fun _ hB => A263190Fidelity.unique hB hA⟩

/-- The same uniqueness statement with the defining coefficient equation expanded. -/
theorem existsUnique_diagonal :
    ∃! A : PowerSeries ℤ, ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (n - 1) (A ^ (n ^ 2)) = (n.factorial : ℤ) ^ 2 :=
  existsUnique

end A263190Fidelity

#print axioms A263190Fidelity.unique
#print axioms A263190Fidelity.existsUnique
#print axioms A263190Fidelity.existsUnique_diagonal
