import AbsoluteGradeComplex
import BidualExact

/-! Integral homological and cohomological exactness for the registered
complex, including the initial augmented coordinate. -/
namespace W112.RegisteredCochainCriterion

open OMA.S_mo_364725 W112.RelativeChains W112.AbsoluteGradeComplex

variable {m : ℕ}

/-- The dual of the augmentation on a nonempty registered vertex set is
injective. This is the empty simplex endpoint of the cochain complex. -/
theorem initial_dual_injective {X : Family m} (a : Fin m) (ha : {a}∈X) :
    Function.Injective (boundary (insert ∅ X) 0).dualMap := by
  intro l k eq
  apply LinearMap.ext
  intro y
  obtain ⟨c,rfl⟩ := augmentation_surjective a ha y
  exact DFunLike.congr_fun eq c

/-- In every positive cardinal grade, the dual of the physical registered
boundary complex is exact if and only if the registered integral homology
vanishes. The first use of transpose at the empty face is justified by the
surjective augmentation. -/
theorem registered_acyclic_iff_dual_exact {X : Family m} (cx : IsComplex X)
    (a : Fin m) (ha : {a}∈X) :
    Acyclic X ↔ ∀ q, Function.Exact (boundary (insert ∅ X) q).dualMap
      (boundary (insert ∅ X) (q+1)).dualMap := by
  rw [registered_acyclic_iff_exact cx]
  constructor
  · intro ex q
    cases q with
    | zero =>
      let h : (Faces (insert ∅ X) 0 → ℤ) →ₗ[ℤ] (Faces (insert ∅ X) 0 → ℤ) := 0
      have endExact : Function.Exact (boundary (insert ∅ X) 0) h := by
        intro y
        exact ⟨fun _ => augmentation_surjective a ha y,fun _ => rfl⟩
      exact W112.IntegralTranspose.finite_free_dual_exact
        (boundary (insert ∅ X) 1) (boundary (insert ∅ X) 0) h (ex 0) endExact
    | succ p =>
      exact W112.IntegralTranspose.finite_free_dual_exact
        (boundary (insert ∅ X) (p+2)) (boundary (insert ∅ X) (p+1))
        (boundary (insert ∅ X) p) (ex (p+1)) (ex p)
  · intro ex q
    exact W112.BidualExact.finite_free_exact_of_dual
      (boundary (insert ∅ X) (q+2)) (boundary (insert ∅ X) (q+1))
      (boundary (insert ∅ X) q) (ex q) (ex (q+1))

end W112.RegisteredCochainCriterion
