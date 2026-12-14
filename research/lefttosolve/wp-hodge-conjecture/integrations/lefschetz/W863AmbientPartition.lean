import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Smooth barycentric coordinates for an ambient finite open cover of a
closed set. No smooth triangulation or Whitney integration is assumed. -/
namespace W863AmbientPartition

open Set Filter
open scoped Manifold ContDiff BigOperators Topology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Fintype ι] {X : Set E}

/-- The ordinary smooth functions underlying a subordinate smooth partition
of unity, with both value and first derivative zero outside its open sets. -/
theorem exists_smooth_coordinates [FiniteDimensional ℝ E] [SigmaCompactSpace E]
    (hX : IsClosed X) (U : ι → Set E) (ho : ∀ i, IsOpen (U i))
    (cover : X ⊆ ⋃ i, U i) :
    ∃ ρ : ι → E → ℝ,
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ i x, 0 ≤ ρ i x) ∧
      (∀ x ∈ X, ∑ i, ρ i x = 1) ∧
      (∀ i, tsupport (ρ i) ⊆ U i) ∧
      (∀ i x, x ∉ U i → ρ i x = 0 ∧ fderiv ℝ (ρ i) x = 0) := by
  classical
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, E)) hX U ho cover
  refine ⟨fun i x => f i x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (f i).contMDiff.contDiff
  · exact f.nonneg
  · intro x hx
    exact f.sum_finsupport' x hx (Finset.subset_univ _)
  · exact hf
  · intro i x hx
    have hn : x ∉ tsupport (fun y => f i y) := fun h => hx (hf i h)
    constructor
    · by_contra h
      exact hn (subset_closure (show x ∈ Function.support (fun y => f i y) from h))
    · exact fderiv_of_notMem_tsupport ℝ hn

/-- The pullback coordinates have derivative sum zero on any open chart
whose image lies in the covered set. This is the affine-hyperplane tangent
condition used in the Whitney differential identity. -/
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_pullback_fderiv_zero (ρ : ι → E → ℝ)
    (normal : ∀ x ∈ X, ∑ i, ρ i x = 1)
    (g : P → E) {D : Set P} (hD : IsOpen D)
    (inside : ∀ q ∈ D, g q ∈ X) {p : P} (hp : p ∈ D)
    (smooth : ∀ i, DifferentiableAt ℝ (fun q => ρ i (g q)) p) :
    ∑ i, fderiv ℝ (fun q => ρ i (g q)) p = 0 := by
  have germ : (fun q => ∑ i, ρ i (g q)) =ᶠ[𝓝 p] (fun _ : P => (1 : ℝ)) :=
    Filter.mem_of_superset (hD.mem_nhds hp) (fun q hq => normal (g q) (inside q hq))
  calc
    ∑ i, fderiv ℝ (fun q => ρ i (g q)) p =
        fderiv ℝ (fun q => ∑ i, ρ i (g q)) p :=
      (fderiv_fun_sum (fun i _ => smooth i)).symm
    _ = fderiv ℝ (fun _ : P => (1 : ℝ)) p := germ.fderiv_eq
    _ = 0 := fderiv_const_apply _

end W863AmbientPartition
