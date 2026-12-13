import W863SmoothBasisCycles

/-! Smooth rational basis cycles admit exact dual complex singular
cohomology classes. This supplies a coordinate test system independent of
any harmonic representative, geometric integration, or cup product. The
dual classes here are singular cohomology classes, not differential forms. -/
noncomputable section

namespace W863SmoothCycleCoordinates

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular

local instance (X : TopCat) (j : ℕ) : Module ℚ ((CChains X).homology j) :=
  Module.compHom _ (algebraMap ℚ ℂ)

local instance (X : TopCat) (j : ℕ) : IsScalarTower ℚ ℂ ((CChains X).homology j) :=
  IsScalarTower.of_compHom ℚ ℂ _

variable {n d j : ℕ} {X : Set (HSpace n)} {ι : Type*} [DecidableEq ι]

/-- Any rational homology basis has smooth representatives and dual complex
cohomology classes giving the Kronecker evaluation matrix. -/
theorem exists_smooth_cycle_coordinates
    (hX : SmoothProj n d X) (b : Module.Basis ι ℚ (rationalHomology j X)) :
    ∃ (C : ι → Chain j (HSpace n)) (inside : ∀ i, ChainIn X (C i))
      (cycles : ∀ i, IsCycle (C i))
      (U : ι → Cohomology ℂ (TopCat.of X) j),
      (∀ i, IsSmoothChain (C i)) ∧
      (∀ i, supportedClass j X (C i) (inside i) (cycles i) = b i) ∧
      (Submodule.span ℂ (Set.range (fun i =>
        qToCHomology (TopCat.of X) j
          (supportedClass j X (C i) (inside i) (cycles i)))) = ⊤) ∧
      (∀ i l, cohomologyEquivDualHomology ℂ (TopCat.of X) j (U i)
        (qToCHomology (TopCat.of X) j
          (supportedClass j X (C l) (inside l) (cycles l))) =
          if l = i then 1 else 0) := by
  obtain ⟨C, inside, cycles, smooth, hclass, hspan⟩ :=
    W863SmoothBasisCycles.exists_smooth_basis_cycles hX b
  let f := fun i : ι => (Algebra.linearMap ℚ ℂ).comp (b.coord i)
  refine ⟨C, inside, cycles,
    fun i => W863DonorPeriods.ofFunctional (TopCat.of X) j (f i),
    smooth, hclass, hspan, ?_⟩
  intro i l
  calc
    cohomologyEquivDualHomology ℂ (TopCat.of X) j
        (W863DonorPeriods.ofFunctional (TopCat.of X) j (f i))
        (qToCHomology (TopCat.of X) j
          (supportedClass j X (C l) (inside l) (cycles l))) =
        f i (supportedClass j X (C l) (inside l) (cycles l)) :=
      W863DonorPeriods.ofFunctional_apply (TopCat.of X) j (f i) _
    _ = if l = i then 1 else 0 := by
      rw [hclass l]
      change algebraMap ℚ ℂ (b.repr (b l) i) = _
      by_cases h : l = i <;> simp [b.repr_self_apply, h]

end W863SmoothCycleCoordinates
