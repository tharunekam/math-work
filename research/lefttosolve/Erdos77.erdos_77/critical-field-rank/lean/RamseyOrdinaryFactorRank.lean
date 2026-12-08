module
public import RamseyFieldEditPower
public import RamseyFinFactorPacking
public import RamseyMatrixCoordinateFactors

public section
namespace Erdos77OrdinaryRank

open Erdos77FactorRigidity Erdos77Universality

theorem factor_of_rank {V K : Type} [Fintype V] [Field K] (M : Matrix V V K) :
    FactorRankAtMost M.rank (fun x y => M x y) := by
  obtain ⟨F,B,eq⟩ := Erdos77MatrixPivots.rank_coordinates M
  exact factor_of_coordinates _ M.rank F B eq

/-- The edit-density inequality with ordinary matrix rank over every field. -/
theorem matrix_rank_edit_density {V K : Type} [Fintype V] [Field K] (G : V → V → Bool)
    (sym : ∀ x y,G x y=G y x) (M : Matrix V V K) (k : Nat) (S : List V)
    (cap : ∀ c T,Mono G c S T → T.length≤k) :
    S.length^2 ≤ (M.rank+k*2^M.rank)*(2*errorCount G (fun x y => M x y) S+S.length) :=
  any_field_edit_density G sym _ M.rank k (factor_of_rank M) S cap

end Erdos77OrdinaryRank

#print axioms Erdos77OrdinaryRank.factor_of_rank
#print axioms Erdos77OrdinaryRank.matrix_rank_edit_density
