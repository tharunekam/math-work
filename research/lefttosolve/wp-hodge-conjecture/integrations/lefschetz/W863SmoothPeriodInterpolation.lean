import W863SmoothCycleCoordinates

/-! Prescribed periods on a smooth rational homology basis have a unique
complex singular cohomology realization. This is an algebraic comparison
interface: it does not identify the realization with a de Rham class. -/
noncomputable section

namespace W863SmoothPeriodInterpolation

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular

local instance (X : TopCat) (j : ℕ) : Module ℚ ((CChains X).homology j) :=
  Module.compHom _ (algebraMap ℚ ℂ)

local instance (X : TopCat) (j : ℕ) : IsScalarTower ℚ ℂ ((CChains X).homology j) :=
  IsScalarTower.of_compHom ℚ ℂ _

variable {n d k : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- A prescribed complex period vector on any rational basis admits a unique
singular cohomology realization on its chosen smooth cycle representatives. -/
theorem exists_smooth_period_interpolation
    (hX : SmoothProj n d X) (b : Module.Basis ι ℚ (rationalHomology (2*k) X)) :
    ∃ (C : ι → Chain (2*k) (HSpace n)) (inside : ∀ i, ChainIn X (C i))
      (cycles : ∀ i, IsCycle (C i)),
      (∀ i, IsSmoothChain (C i)) ∧
      (∀ i, supportedClass (2*k) X (C i) (inside i) (cycles i) = b i) ∧
      ∀ v : ι → ℂ, ∃! u : Cohomology ℂ (TopCat.of X) (2*k),
        ∀ i, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
          (qToCHomology (TopCat.of X) (2*k)
            (supportedClass (2*k) X (C i) (inside i) (cycles i))) = v i := by
  obtain ⟨C, inside, cycles, smooth, hclass, hspan⟩ :=
    W863SmoothBasisCycles.exists_smooth_basis_cycles hX b
  refine ⟨C, inside, cycles, smooth, hclass, ?_⟩
  intro v
  let f := b.constr ℚ v
  let u := W863DonorPeriods.ofFunctional (TopCat.of X) (2*k) f
  have hu : ∀ i, cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
      (qToCHomology (TopCat.of X) (2*k)
        (supportedClass (2*k) X (C i) (inside i) (cycles i))) = v i := by
    intro i
    rw [hclass i]
    exact (W863DonorPeriods.ofFunctional_apply _ _ f (b i)).trans
      (b.constr_basis ℚ v i)
  refine ⟨u, hu, ?_⟩
  intro w hw
  exact W863CycleGeneratorComparison.eq_of_spanning_evaluations _ hspan w u
    (fun i => (hw i).trans (hu i).symm)

end W863SmoothPeriodInterpolation
