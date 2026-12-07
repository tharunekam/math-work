module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Nat.Find

public section

namespace Erdos77Alternating

open LinearMap Module Submodule
open scoped Pointwise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem extend_isotropic (B : LinearMap.BilinForm K V) (alt : B.IsAlt)
    (W : Submodule K V) (iso : W ≤ B.orthogonal W) (x : V) (hx : x∈B.orthogonal W) :
    W ⊔ K ∙ x ≤ B.orthogonal (W ⊔ K ∙ x) := by
  intro z hz y hy
  obtain ⟨u,hu,u',hu',rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu'
  obtain ⟨v,hv,v',hv',rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv'
  have uv : B u v=0 := iso hv u hu
  have ux : B u x=0 := hx u hu
  have xv : B x v=0 := alt.isRefl v x (hx v hv)
  change B (u+a • x) (v+b • x)=0
  simp [map_add,uv,ux,xv,alt.self_eq_zero]

/-- A finite-dimensional alternating form, including a degenerate one, has a
self-orthogonal subspace of codimension exactly half the rank of the form. -/
theorem exists_half_rank_quotient (B : LinearMap.BilinForm K V) (alt : B.IsAlt) :
    ∃ W : Submodule K V, B.orthogonal W=W ∧
      2*finrank K (V ⧸ W)=finrank K (LinearMap.range B) := by
  classical
  let P (n : ℕ) := ∃ W : Submodule K V,W≤B.orthogonal W ∧ finrank K W=n
  have base : P 0 := ⟨⊥,bot_le,by simp⟩
  obtain ⟨W,iso,dim⟩ := Nat.findGreatest_spec (n := finrank K V) (Nat.zero_le _) base
  have best (U : Submodule K V) (hi : U≤B.orthogonal U) : finrank K U ≤ finrank K W := by
    rw [dim]
    exact Nat.le_findGreatest (Submodule.finrank_le U) (show P (finrank K U) from ⟨U,hi,rfl⟩)
  have self : B.orthogonal W=W := by
    refine le_antisymm ?_ iso
    intro x hx
    have hm := best (W ⊔ K ∙ x) (extend_isotropic B alt W iso x hx)
    have e : W=W ⊔ K ∙ x := Submodule.eq_of_le_of_finrank_le le_sup_left hm
    have mem : x∈W ⊔ K ∙ x := le_sup_right (Submodule.subset_span (Set.mem_singleton x))
    simpa only [←e] using mem
  have radical : B.orthogonal ⊤≤W := by
    intro x hx
    rw [←self]
    exact fun y hy => hx y (Submodule.mem_top)
  have sizes := LinearMap.BilinForm.finrank_add_finrank_orthogonal alt.isRefl W
  rw [self,inf_eq_right.mpr radical,LinearMap.BilinForm.orthogonal_top_eq_ker alt.isRefl] at sizes
  have rk := LinearMap.finrank_range_add_finrank_ker B
  have q := Submodule.finrank_quotient_add_finrank W
  exact ⟨W,self,by omega⟩

end Erdos77Alternating

#print axioms Erdos77Alternating.exists_half_rank_quotient
