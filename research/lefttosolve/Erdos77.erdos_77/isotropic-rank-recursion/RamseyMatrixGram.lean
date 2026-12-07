import RamseyIsotropicRank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Quotient.Bilinear

open Module LinearMap
open scoped Matrix

namespace RamseyIsotropic

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Removing the radical of the symmetric matrix form leaves exactly its
ordinary matrix rank. -/
theorem matrix_radical_dimension (A : Matrix ι ι F) (symmetric : A.IsSymm) :
    finrank F ((ι → F) ⧸ LinearMap.ker (Matrix.toBilin' A)) = A.rank := by
  have sym := Matrix.isSymm_toBilin'_iff_isSymm.mpr symmetric
  have kernels : LinearMap.ker (Matrix.toBilin' A) = LinearMap.ker A.mulVecLin := by
    ext x
    constructor
    · intro hx
      change Matrix.toBilin' A x = 0 at hx
      change A.mulVec x = 0
      funext i
      have z := LinearMap.congr_fun hx (Pi.single i 1)
      rw [sym.eq x _,Matrix.toBilin'_apply',Matrix.single_one_dotProduct] at z
      exact z
    · intro hx
      change A.mulVec x = 0 at hx
      change Matrix.toBilin' A x = 0
      apply LinearMap.ext
      intro y
      rw [sym.eq x y,Matrix.toBilin'_apply',hx,Matrix.dotProduct_zero]
      rfl
  have dq := (LinearMap.ker (Matrix.toBilin' A)).finrank_quotient_add_finrank
  have dm := A.mulVecLin.finrank_range_add_finrank_ker
  have dk := congrArg (fun S : Submodule F (ι → F) => finrank F S) kernels
  change finrank F ((ι → F) ⧸ LinearMap.ker (Matrix.toBilin' A)) =
    finrank F (LinearMap.range A.mulVecLin)
  omega

private abbrev QuotGram (A : Matrix ι ι F) :=
  (ι → F) ⧸ LinearMap.ker (Matrix.toBilin' A)

private noncomputable def quotientForm (A : Matrix ι ι F) (sym : A.IsSymm) :
    LinearMap.BilinForm F (QuotGram A) :=
  LinearMap.IsRefl.liftQ₂ (Matrix.toBilin' A) (LinearMap.ker (Matrix.toBilin' A))
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym).isRefl le_rfl

private theorem quotient_symmetric (A : Matrix ι ι F) (sym : A.IsSymm) :
    (quotientForm A sym).IsSymm := by
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker (Matrix.toBilin' A)) x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker (Matrix.toBilin' A)) y
  exact (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym).eq u v

private theorem quotient_nondegenerate (A : Matrix ι ι F) (sym : A.IsSymm) :
    (quotientForm A sym).Nondegenerate := by
  have left : (quotientForm A sym).SeparatingLeft := by
    intro x hx
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker (Matrix.toBilin' A)) x
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.ker (Matrix.toBilin' A))).mpr
    change Matrix.toBilin' A u = 0
    apply LinearMap.ext
    intro y
    exact hx (Submodule.Quotient.mk y)
  refine ⟨left,?_⟩
  intro y hy
  apply left
  intro x
  exact ((quotient_symmetric A sym).eq y x).trans (hy x)

/-- Direct rank inequality for an actual symmetric matrix, in every
characteristic. The selected rows have a zero principal block, and each of
them is constant across the cell. No basis or Gram factorization is assumed. -/
theorem matrix_constant_cell {S T : Type*} [Fintype S] [Fintype T]
    (A : Matrix ι ι F) (sym : A.IsSymm) (e : S → ι) (v : T → ι) (anchor : T)
    (emptyBlock : ∀ a b, A (e a) (e b) = 0)
    (fixed : ∀ a j, A (e a) (v j) = A (e a) (v anchor)) :
    (A.submatrix v v).rank + 2*(A.submatrix e id).rank ≤ A.rank+2 := by
  classical
  let B := quotientForm A sym
  let x : ι → QuotGram A := fun i => Submodule.Quotient.mk (Pi.single i 1)
  have gram (i j : ι) : B (x i) (x j) = A i j := Matrix.toBilin'_single A i j
  let U := Submodule.span F (Set.range (fun a => x (e a)))
  have bs : B.IsSymm := quotient_symmetric A sym
  have iso : U ≤ B.orthogonal U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩ w hw
    have vanishing : U ≤ LinearMap.ker (B (x (e a))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      exact (gram (e a) (e b)).trans (emptyBlock a b)
    exact (bs.eq w (x (e a))).trans (vanishing hw)
  let pattern := (B (x (v anchor))).domRestrict U
  have constant (j : T) (u : U) : B u.val (x (v j)) = pattern u := by
    have equal : U ≤ LinearMap.ker (B (x (v j)) - B (x (v anchor))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change B (x (v j)) (x (e a)) - B (x (v anchor)) (x (e a)) = 0
      rw [bs.eq (x (v j)) (x (e a)),bs.eq (x (v anchor)) (x (e a)),gram,gram,fixed,sub_self]
    have h := equal u.property
    change B (x (v j)) u.val - B (x (v anchor)) u.val = 0 at h
    exact (bs.eq _ _).trans (sub_eq_zero.mp h)
  let evaluate : QuotGram A →ₗ[F] (ι → F) :=
    { toFun := fun z i => B z (x i)
      map_add' := fun a b => by funext i; simp
      map_smul' := fun a b => by funext i; simp }
  have rowspan : Submodule.span F (Set.range (A.submatrix e id).row) ≤ U.map evaluate := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨x (e a),Submodule.subset_span ⟨a,rfl⟩,?_⟩
    funext i
    exact gram (e a) i
  have rowrank : (A.submatrix e id).rank ≤ finrank F U := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (Submodule.finrank_mono rowspan).trans (Submodule.finrank_map_le evaluate U)
  have estimate := constant_pattern_rank B (quotient_nondegenerate A sym) bs.isRefl U iso
    (fun j => x (v j)) pattern constant
  have matrixEq : Matrix.of (fun i j : T => B (x (v i)) (x (v j))) = A.submatrix v v := by
    ext i j
    exact gram (v i) (v j)
  rw [matrixEq,matrix_radical_dimension A sym] at estimate
  omega

end RamseyIsotropic

#print axioms RamseyIsotropic.matrix_radical_dimension
#print axioms RamseyIsotropic.matrix_constant_cell
