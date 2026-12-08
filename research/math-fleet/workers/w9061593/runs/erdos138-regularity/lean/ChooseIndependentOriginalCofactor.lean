import AmbientIntegerCofactorWitness

namespace E138Regularity.Higher
open Finset Matrix Module
open scoped BigOperators

/-- Independent integer rows have a nonzero integer minor on original
columns. The chosen columns span the full real column space. -/
theorem original_integer_rows_have_nonsingular_minor (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℤ)
    (independent : LinearIndependent ℝ ((A.map (Int.castRingHom ℝ)).row)) :
    ∃ e : Fin r ↪ Fin d, (A.submatrix id e).det≠0 := by
  classical
  let B := A.map (Int.castRingHom ℝ)
  obtain ⟨ι,f,inj,span,free⟩ := exists_linearIndependent' ℝ B.col
  let _ : Finite ι := Finite.of_injective f inj
  let _ : Fintype ι := Fintype.ofFinite ι
  have count : Fintype.card ι=r := calc
    _ = finrank ℝ (Submodule.span ℝ (Set.range (B.col ∘ f))) := (finrank_span_eq_card free).symm
    _ = finrank ℝ (Submodule.span ℝ (Set.range B.col)) := by rw [span]
    _ = B.rank := B.rank_eq_finrank_span_cols.symm
    _ = Fintype.card (Fin r) := independent.rank_matrix
    _ = r := Fintype.card_fin r
  let eq : Fin r ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin,count])
  let e : Fin r ↪ Fin d := ⟨f ∘ eq,inj.comp eq.injective⟩
  let M := A.submatrix id e
  let MR := M.map (Int.castRingHom ℝ)
  have good : LinearIndependent ℝ MR.col := free.comp eq eq.injective
  have unit : IsUnit MR := Matrix.linearIndependent_cols_iff_isUnit.mp good
  have nz : MR.det≠0 := (MR.isUnit_iff_isUnit_det.mp unit).ne_zero
  refine ⟨e,?_⟩
  intro zero
  have cast := (Int.castRingHom ℝ).map_det M
  change (Int.castRingHom ℝ) M.det=MR.det at cast
  have killed : M.det=0 := zero
  rw [killed,map_zero] at cast
  exact nz cast.symm

/-- The new physical integer correction exists with the full factorial
budget as soon as the accumulated original rows are independent. -/
theorem choose_independent_original_cofactor (r d W : ℕ) (A : Matrix (Fin (r+1)) (Fin d) ℤ)
    (small : ∀ i j, |A i j|≤(W:ℤ)) (pivot : Fin (r+1))
    (independent : LinearIndependent ℝ ((A.map (Int.castRingHom ℝ)).row)) :
    ∃ (v : Fin d → ℤ) (g : ℤ), g≠0 ∧ |g|≤((r+1).factorial:ℤ)*(W:ℤ)^(r+1) ∧
      (∀ i, |v i|≤(r.factorial:ℤ)*(W:ℤ)^r) ∧
      ∀ i, (∑ j : Fin d, A i j*v j)=if i=pivot then g else 0 := by
  obtain ⟨e,nz⟩ := original_integer_rows_have_nonsingular_minor (r+1) d A independent
  obtain ⟨v,coords,actual,bound⟩ := ambient_integer_cofactor_witness r d W A small e pivot
  exact ⟨v,_,nz,bound,coords,actual⟩

end E138Regularity.Higher
