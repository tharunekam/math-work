module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section
namespace Erdos77MatrixPivots

/-- Over any field, finitely many distinguishing columns can be chosen
with cardinality exactly the ordinary rank of the entire matrix. -/
theorem exists_determining_columns {V W K : Type} [Fintype W] [Field K] (M : Matrix V W K) :
    ∃ P : Finset W, P.card=M.rank ∧
      ∀ x y : V, (∀ p∈P, M x p=M y p) → ∀ z, M x z=M y z := by
  classical
  obtain ⟨ι,a,inj,spans,indep⟩ := exists_linearIndependent' K M.col
  let _ : Finite ι := Finite.of_injective a inj
  let _ : Fintype ι := Fintype.ofFinite ι
  let P := Finset.univ.image a
  refine ⟨P,?_,?_⟩
  · calc
      P.card = Fintype.card ι := by
        simp only [P,Finset.card_image_of_injective _ inj,Finset.card_univ]
      _ = M.rank := by
        rw [M.rank_eq_finrank_span_cols,← spans,finrank_span_eq_card indep]
  · intro x y equal z
    let E : Submodule K (V → K) :=
      { carrier := {v | v x=v y}
        zero_mem' := rfl
        add_mem' := by
          intro v w hv hw
          change v x=v y at hv
          change w x=w y at hw
          change v x+w x=v y+w y
          rw [hv,hw]
        smul_mem' := by
          intro c v hv
          change v x=v y at hv
          change c*v x=c*v y
          rw [hv] }
    have sub : Submodule.span K (Set.range (M.col ∘ a)) ≤ E := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact equal (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [spans] at sub
    have hz : M.col z∈E := sub (Submodule.subset_span (Set.mem_range_self z))
    exact hz

end Erdos77MatrixPivots

#print axioms Erdos77MatrixPivots.exists_determining_columns
