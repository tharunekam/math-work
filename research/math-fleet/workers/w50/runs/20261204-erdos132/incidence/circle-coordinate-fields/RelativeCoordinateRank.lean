import RelativeFieldGenerators
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.Finite

namespace Erdos132.RelativeCoordinateRank
open Finset IntermediateField CircleFieldStep ArbitraryFieldRows
open scoped Classical ComplexConjugate

/-- The algebraic-matroid rank of an arbitrary collection of physical
coordinate values algebraic over a supplied finite set. -/
theorem rank_of_algebraic (F : IntermediateField ℚ ℂ) (T : Finset ℂ) (X : Set ℂ)
    (alg : ∀ z ∈ X, IsAlgebraic (IntermediateField.adjoin F (T : Set ℂ)) z) :
    (AlgebraicIndependent.matroid F ℂ).cRk X ≤ (T.card : Cardinal) := by
  let N := AlgebraicIndependent.matroid F ℂ
  have inclusion : X ⊆ N.closure (T : Set ℂ) := by
    intro z hz
    rw [show N = AlgebraicIndependent.matroid F ℂ from rfl, AlgebraicIndependent.matroid_closure_eq]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (alg z hz)
  calc
    N.cRk X ≤ N.cRk (N.closure (T : Set ℂ)) := N.cRk_le_of_subset inclusion
    _ = N.cRk (T : Set ℂ) := N.cRk_closure _
    _ ≤ Cardinal.mk (T : Set ℂ) := N.cRk_le_cardinalMk _
    _ = _ := Cardinal.mk_coe_finset

/-- If the tower is minimal among algebraically closed extensions
at every step, every terminal coordinate is algebraic over the
explicit compressed set of generators. -/
theorem algebraic (K : ℕ → IntermediateField ℚ ℂ) (U : ℕ → Finset ℂ) (p : ℕ → ℂ)
    (s : ℕ)
    (next : ∀ i < s, ∀ L : IntermediateField ℚ ℂ, IsAlgClosed L → K i ≤ L →
      p i ∈ L → conj (p i) ∈ L → K (i+1) ≤ L)
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    ∀ z ∈ K s, IsAlgebraic (IntermediateField.adjoin (K 0)
        (RelativeFieldGenerators.generators K U p s : Set ℂ)) z := by
  let T := RelativeFieldGenerators.generators K U p s
  let G := IntermediateField.adjoin (K 0) (T : Set ℂ)
  let H := (algebraicClosure G ℂ).restrictScalars ℚ
  have good : IsAlgClosed H := by
    change IsAlgClosed (algebraicClosure G ℂ)
    exact (IsAlgClosed.algebraicClosure_eq_bot_iff _ ℂ).mp
      (algebraicClosure.algebraicClosure_eq_bot G ℂ)
  have incl (z : ℂ) (hz : z ∈ G) : z ∈ H := by
    change z ∈ algebraicClosure G ℂ
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A := ℂ) (⟨z,hz⟩ : G))
  have base : K 0 ≤ H := by
    intro x hx
    exact incl _ (G.algebraMap_mem (⟨x,hx⟩ : K 0))
  have members (x : ℂ) (hx : x ∈ T) : x ∈ H := incl _ (IntermediateField.subset_adjoin (K 0) _ hx)
  have all := RelativeFieldGenerators.span K U p s (fun L => IsAlgClosed L)
    next no bk ck H good base members
  intro z hz
  exact mem_algebraicClosure_iff.mp (show z ∈ algebraicClosure G ℂ from all hz)

/-- Rank here is the actual Mathlib algebraic-matroid cardinal rank
over the initial field, not the number of steps declared by the tower. -/
theorem coordinate_rank (K : ℕ → IntermediateField ℚ ℂ) (U : ℕ → Finset ℂ)
    (p : ℕ → ℂ) (s : ℕ) (X : Set ℂ) (contained : X ⊆ (K s : Set ℂ))
    (next : ∀ i < s, ∀ L : IntermediateField ℚ ℂ, IsAlgClosed L → K i ≤ L →
      p i ∈ L → conj (p i) ∈ L → K (i+1) ≤ L)
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    (AlgebraicIndependent.matroid (K 0) ℂ).cRk X ≤
      ((RelativeFieldGenerators.generators K U p s).card : Cardinal) :=
  rank_of_algebraic (K 0) _ X (fun x hx => algebraic K U p s next no bk ck x (contained hx))

end Erdos132.RelativeCoordinateRank
#print axioms Erdos132.RelativeCoordinateRank.rank_of_algebraic
#print axioms Erdos132.RelativeCoordinateRank.algebraic
#print axioms Erdos132.RelativeCoordinateRank.coordinate_rank
