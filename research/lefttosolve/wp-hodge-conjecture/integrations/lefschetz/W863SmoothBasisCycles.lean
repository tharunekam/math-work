import W863GeneratorPairingComparison
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! The spanning cycle input in the double-generator comparison can be
constructed from any rational singular homology basis. The exact registered
smooth representative theorem supplies the cycles, and coefficient base
change transports the chosen basis to complex homology. No harmonic form
or period-comparison theorem is asserted here. -/
noncomputable section

namespace W863SmoothBasisCycles

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863SingularClasses
open W863HomologyImage AlgebraicTopology.Singular

-- Match the instances in W863DonorPeriods.
local instance (X : TopCat) (j : ℕ) : Module ℚ ((CChains X).homology j) :=
  Module.compHom _ (algebraMap ℚ ℂ)

local instance (X : TopCat) (j : ℕ) : IsScalarTower ℚ ℂ ((CChains X).homology j) :=
  IsScalarTower.of_compHom ℚ ℂ _

variable {n d j : ℕ} {X : Set (HSpace n)} {ι : Type*}

/-- Any rational homology basis admits supported smooth rational cycle
representatives whose coefficient images span the complex homology. -/
theorem exists_smooth_basis_cycles
    (hX : SmoothProj n d X) (b : Module.Basis ι ℚ (rationalHomology j X)) :
    ∃ (C : ι → Chain j (HSpace n)) (inside : ∀ i, ChainIn X (C i))
      (cycles : ∀ i, IsCycle (C i)),
      (∀ i, IsSmoothChain (C i)) ∧
      (∀ i, supportedClass j X (C i) (inside i) (cycles i) = b i) ∧
      Submodule.span ℂ (Set.range (fun i =>
        qToCHomology (TopCat.of X) j
          (supportedClass j X (C i) (inside i) (cycles i)))) = ⊤ := by
  classical
  choose C inside smooth cycles hclass using
    (fun i : ι => exists_smooth_representative hX j (b i))
  refine ⟨C, inside, cycles, smooth, hclass, ?_⟩
  let bc := (qToCHomology_isBaseChange (TopCat.of X) j).basis b
  have he : (fun i => qToCHomology (TopCat.of X) j
      (supportedClass j X (C i) (inside i) (cycles i))) =
      (fun i => bc i) := by
    funext i
    rw [hclass i]
    exact ((qToCHomology_isBaseChange (TopCat.of X) j).basis_apply b i).symm
  rw [he]
  exact bc.span_eq

end W863SmoothBasisCycles
