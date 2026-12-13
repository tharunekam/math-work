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
  let bc : Module.Basis ι ℂ (Homology ℂ (TopCat.of X) j) :=
    (qToCHomology_isBaseChange (TopCat.of X) j).basis b
  let e := cohomologyEquivDualHomology ℂ (TopCat.of X) j
  refine ⟨C, inside, cycles, fun i => e.symm (bc.coord i), smooth, hclass, hspan, ?_⟩
  intro i l
  have he : qToCHomology (TopCat.of X) j
      (supportedClass j X (C l) (inside l) (cycles l)) = bc l := by
    rw [hclass l]
    exact ((qToCHomology_isBaseChange (TopCat.of X) j).basis_apply b l).symm
  change e (e.symm (bc.coord i)) (qToCHomology (TopCat.of X) j
    (supportedClass j X (C l) (inside l) (cycles l))) = _
  rw [he]
  calc
    e (e.symm (bc.coord i)) (bc l) = (bc.coord i) (bc l) :=
      congrArg (fun f => f (bc l))
        (e.apply_symm_apply (bc.coord i))
    _ = if l = i then 1 else 0 := bc.repr_self_apply l i

end W863SmoothCycleCoordinates
