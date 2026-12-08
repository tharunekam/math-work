import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace Erdos77FixedPartRank

open LinearMap
open Module

/-- Projecting onto common rows and restricting to common columns separately spend rank
on top of the rank of the difference. No common basis for the restrictions is required. -/
theorem linear_budget {K X Y P Q : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (f g : X →ₗ[K] Y) (p : Y →ₗ[K] P) (q : Q →ₗ[K] X)
    (rows : p.comp f = p.comp g) (cols : f.comp q = g.comp q) :
    finrank K (range (f-g)) + finrank K (range (p.comp f)) +
      finrank K (range (f.comp q)) ≤ finrank K (range f) + finrank K (range g) := by
  let S := range f ⊔ range g
  let h := p.comp S.subtype
  have insideF : range f ≤ S := le_sup_left
  have insideG : range g ≤ S := le_sup_right
  have diff : range (f-g) ≤ (ker h).map S.subtype := by
    rintro y ⟨x,rfl⟩
    refine ⟨⟨f x-g x,S.sub_mem (insideF ⟨x,rfl⟩) (insideG ⟨x,rfl⟩)⟩,?_,rfl⟩
    change p (f x-g x) = 0
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun rows x
  have restrictedRows : range (p.comp f) ≤ range h := by
    rintro y ⟨x,rfl⟩
    exact ⟨⟨f x, insideF ⟨x,rfl⟩⟩,rfl⟩
  have commonCols : range (f.comp q) ≤ range f ⊓ range g := by
    rintro y ⟨x,rfl⟩
    exact ⟨⟨q x,rfl⟩,⟨q x,(DFunLike.congr_fun cols x).symm⟩⟩
  have hd := (Submodule.finrank_mono diff).trans_eq (Submodule.finrank_map_subtype_eq S (ker h))
  have hr := Submodule.finrank_mono restrictedRows
  have hc := Submodule.finrank_mono commonCols
  have hn := h.finrank_range_add_finrank_ker
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range f) (range g)
  change finrank K S + _ = _ at hs
  omega

/-- Matrix form of the common-row and common-column bound, also valid for nonsymmetric
rectangular matrices. -/
theorem matrix_budget {K I J P Q : Type*} [Field K] [Fintype I] [Fintype J]
    [Fintype P] [Fintype Q]
    (A B : Matrix I J K) (L : Matrix P I K) (R : Matrix J Q K)
    (rows : L*A=L*B) (cols : A*R=B*R) :
    (A-B).rank+(L*A).rank+(A*R).rank ≤ A.rank+B.rank := by
  have hm (C D : Matrix I J K) : (C-D).mulVecLin=C.mulVecLin-D.mulVecLin := by
    ext1 x
    exact Matrix.sub_mulVec C D x
  have rows' := congrArg Matrix.mulVecLin rows
  have cols' := congrArg Matrix.mulVecLin cols
  simp only [Matrix.mulVecLin_mul] at rows' cols'
  simpa only [Matrix.rank,hm,Matrix.mulVecLin_mul] using
    linear_budget A.mulVecLin B.mulVecLin L.mulVecLin R.mulVecLin rows' cols'

end Erdos77FixedPartRank
#print axioms Erdos77FixedPartRank.linear_budget
#print axioms Erdos77FixedPartRank.matrix_budget
