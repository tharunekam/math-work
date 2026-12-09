import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

namespace BealFiveThree

/-- If a quadratic twist anticommutes at an inert element, its intertwiner
has a nonzero proper eigenspace stable under every inertia operator. -/
theorem proper_inertia_subspace {K V I : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (two_ne : (2:K) ≠ 0) (S R : V ≃ₗ[K] V) (inertia : I → Module.End K V)
    (inert : ∀ v, S (R v) = -(R (S v)))
    (unramified : ∀ i v, S (inertia i v) = inertia i (S v)) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ i v, v ∈ W → inertia i v ∈ W := by
  let f : Module.End K V := S.toLinearMap
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  refine ⟨f.eigenspace c, hc, ?_, ?_⟩
  · intro full
    have scalar (v : V) : S v = c • v := by
      apply Module.End.mem_eigenspace_iff.mp (f := f)
      rw [full]
      exact Submodule.mem_top
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    have same : R (S v) = S (R v) := by
      rw [scalar v, map_smul, scalar (R v)]
    have neg : S (R v) = -(S (R v)) := (inert v).trans (congrArg Neg.neg same)
    have twice : (2:K) • S (R v) = 0 := calc
      (2:K) • S (R v) = S (R v) + S (R v) := two_smul _ _
      _ = S (R v) + -(S (R v)) := congrArg (fun w => S (R v)+w) neg
      _ = 0 := add_neg_cancel _
    have zero := (smul_eq_zero.mp twice).resolve_left two_ne
    have rv : R v = 0 := S.injective (zero.trans S.map_zero.symm)
    exact hv (R.injective (rv.trans R.map_zero.symm))
  · intro i v hv
    have ev : S v = c • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change S (inertia i v) = c • inertia i v
    rw [unramified, ev, map_smul]

#print axioms proper_inertia_subspace
end BealFiveThree
