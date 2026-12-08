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
  unfold Matrix.rank
  rw [hm, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  exact
    linear_budget A.mulVecLin B.mulVecLin L.mulVecLin R.mulVecLin rows' cols'

/-- For a field endomorphism fixing every off-diagonal entry, count the moved diagonal
entries while also charging the ranks of selected fixed rows and columns. The factorization
over D works for non-surjective endomorphisms, including Frobenius in an imperfect field. -/
theorem moved_diagonal_budget {K I D P Q : Type*} [Field K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype D] [Fintype P] [Fintype Q]
    (σ : K →+* K) (X : Matrix I D K) (Y : Matrix D I K)
    (A : Matrix I I K) (hA : A=X*Y) (L : Matrix P I K) (R : Matrix I Q K)
    (off : ∀ i j, i≠j → A i j=σ (A i j))
    (rows : L*A=L*(A.map σ)) (cols : A*R=(A.map σ)*R) :
    Fintype.card {i : I // A i i≠σ (A i i)} + (L*A).rank + (A*R).rank ≤
      2*Fintype.card D := by
  have hm := matrix_budget A (A.map σ) L R rows cols
  have hd : A-A.map σ=Matrix.diagonal (fun i => A i i-σ (A i i)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp
    · change A i j-σ (A i j)=Matrix.diagonal (fun i => A i i-σ (A i i)) i j
      rw [Matrix.diagonal_apply_ne _ h, sub_eq_zero]
      exact off i j h
  rw [hd,Matrix.rank_diagonal] at hm
  simp only [sub_ne_zero] at hm
  have h1 : A.rank≤Fintype.card D := by
    rw [hA]
    exact (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  have h2 : (A.map σ).rank≤Fintype.card D := by
    rw [hA,Matrix.map_mul]
    exact (Matrix.rank_mul_le_left (X.map σ) (Y.map σ)).trans (X.map σ).rank_le_card_width
  omega

end Erdos77FixedPartRank
#print axioms Erdos77FixedPartRank.linear_budget
#print axioms Erdos77FixedPartRank.matrix_budget
#print axioms Erdos77FixedPartRank.moved_diagonal_budget
