module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free

public section
namespace Erdos77MatrixPivots

/-- A finite field matrix has a dot-product representation indexed by its
actual Mathlib rank, using coordinates in a basis of the column space. -/
theorem rank_coordinates {V K : Type} [Fintype V] [Field K] (M : Matrix V V K) :
    ∃ F : V → Fin M.rank → K, ∃ B : Fin M.rank → V → K,
       ∀ x y,M x y=∑ i,F x i*B i y := by
  classical
  let U := Submodule.span K (Set.range M.col)
  let b := Module.finBasis K U
  let v (y : V) : U := ⟨M.col y,Submodule.subset_span (Set.mem_range_self y)⟩
  rw [M.rank_eq_finrank_span_cols]
  refine ⟨fun x i => ((b i : U) : V → K) x,fun i y => b.repr (v y) i,?_⟩
  intro x y
  have h := congrArg (fun z : U => (z : V → K) x) (b.sum_repr (v y))
  have ev : ((v y : U) : V → K) x=M x y := Matrix.col_apply M y x
  rw [← ev]
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mul_comm] using h.symm

end Erdos77MatrixPivots

#print axioms Erdos77MatrixPivots.rank_coordinates
