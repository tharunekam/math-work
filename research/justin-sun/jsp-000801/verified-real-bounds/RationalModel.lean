module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic

/-! A rational-valued additive specialization preserving strict inequalities
on an arbitrary finite configuration of real numbers. -/
@[expose] public section
namespace JSP801
open Finset Module

/-- A finite list of strict positive linear conditions is open in the
coordinates of the values of a rational linear functional on a Hamel basis. -/
theorem exists_rational_positive_functional (T : Finset ℝ) (pos : ∀ x ∈ T, 0 < x) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ T, 0 < L x := by
  classical
  let I := ↥(Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Basis I ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  let ev (x : ℝ) (r : I → ℝ) : ℝ :=
    ∑ i ∈ (b.repr x).support, ((b.repr x i : ℚ) : ℝ) * r i
  have cont (x) : Continuous (ev x) := by
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have orig (x) : ev x b = x := by
    simpa [ev,Finsupp.linearCombination_apply,Finsupp.sum,Rat.smul_def] using b.linearCombination_repr x
  let U : Set (I → ℝ) := ⋂ x ∈ T, {r | 0 < ev x r}
  have op : IsOpen U := isOpen_biInter_finset fun x _ ↦ isOpen_lt continuous_const (cont x)
  have non : U.Nonempty := ⟨b,by simpa [U,orig] using pos⟩
  have dense : DenseRange (Pi.map (fun _ : I ↦ ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  obtain ⟨r,hr⟩ := dense.exists_mem_open op non
  let L : ℝ →ₗ[ℚ] ℚ := b.constr ℚ r
  refine ⟨L,?_⟩
  intro x hx
  have h : 0 < ev x (fun i ↦ (r i : ℝ)) := Set.mem_iInter₂.mp hr x hx
  have e : (L x : ℝ) = ev x (fun i ↦ (r i : ℝ)) := by
    dsimp [L,ev]
    rw [Basis.constr_apply,Finsupp.sum]
    simp only [smul_eq_mul,Rat.cast_sum,Rat.cast_mul]
  exact_mod_cast (show 0 < ((L x : ℚ) : ℝ) from e ▸ h)

/-- Preserve strict order on the finite set, including comparisons to zero. -/
theorem exists_rational_order_model (A : Finset ℝ) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, StrictMonoOn L ((insert 0 A : Finset ℝ) : Set ℝ) := by
  classical
  let S := insert 0 A
  let T := ((S ×ˢ S).image fun p : ℝ × ℝ ↦ p.2-p.1).filter (0 < ·)
  obtain ⟨L,h⟩ := exists_rational_positive_functional T fun _ hx ↦ (Finset.mem_filter.mp hx).2
  refine ⟨L,?_⟩
  intro a ha c hc hlt
  have mem : c-a ∈ T := Finset.mem_filter.mpr ⟨
    Finset.mem_image.mpr ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,rfl⟩, sub_pos.mpr hlt⟩
  simpa only [map_sub,sub_pos] using h _ mem

#print axioms exists_rational_positive_functional
#print axioms exists_rational_order_model
end JSP801
