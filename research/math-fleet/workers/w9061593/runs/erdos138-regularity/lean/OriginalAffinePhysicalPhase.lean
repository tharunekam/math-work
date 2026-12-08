import SignedPolynomialPhaseSelection

namespace E138Regularity.Higher
open Finset Polynomial Complex OMA.PhaseComponents
open scoped BigOperators ComplexConjugate

/-- Any character on a cyclic host, evaluated on actual integer lifts,
is one real linear phase on the integers. -/
theorem true_character_integer_turn {p:ℕ} [NeZero p] (χ:AddChar (ZMod p) ℂ) :
    ∃ θ:ℝ,∀ j:ℤ,χ (j:ZMod p)=turn (θ*(j:ℝ)) := by
  let z:=χ (1:ZMod p)
  let θ:=z.arg/(2*Real.pi)
  have az:turn θ=z:=by
    have val:2*Real.pi*θ=z.arg:=by
      dsimp [θ];field_simp [Real.pi_ne_zero]
    simpa only [turn,val,show ‖z‖=1 from χ.norm_apply _,Complex.ofReal_one,one_mul] using
      (show ‖z‖*Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)=z by
        rw [val];exact Complex.norm_mul_exp_arg_mul_I z)
  refine ⟨θ,?_⟩
  intro j
  have chars:χ (j:ZMod p)=z^j:=by
    simpa [z,zsmul_eq_mul] using χ.map_zsmul_eq_zpow j (1:ZMod p)
  rw [chars,←az]
  unfold turn
  rw [←Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Lift every coefficient to its ordinary integer representative, with
no increase in degree. -/
theorem original_polynomial_integer_lift {p D:ℕ} [NeZero p] (P:(ZMod p)[X])
    (degree:P.natDegree≤D) :
    ∃ Q:ℤ[X],Q.natDegree≤D ∧ Q.map (Int.castRingHom (ZMod p))=P := by
  classical
  let term:=fun i:ℕ=>monomial i ((P.coeff i).val:ℤ)
  let Q:ℤ[X]:=∑ i∈range (D+1),term i
  have bound (S:Finset ℕ) (h:∀ i∈S,i≤D) : (∑ i∈S,term i).natDegree≤D := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi]
      apply natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (h i (mem_insert_self _ _)))
      exact ih (fun j hj=>h j (mem_insert_of_mem hj))
  refine ⟨Q,bound _ (fun i hi=>by have u:=mem_range.mp hi;omega),?_⟩
  calc
    Q.map (Int.castRingHom (ZMod p))=∑ i∈range (D+1),monomial i (P.coeff i) := by
      simp [Q,term,Polynomial.map_sum,map_monomial,ZMod.natCast_zmod_val]
    _ = P := (P.as_sum_range' (D+1) (by omega)).symm

/-- The phase along any actual integer affine index map is one ordinary
real polynomial of the same degree. Different earlier cyclic hosts may
therefore be combined after their ordinary support lifts are chosen. -/
theorem original_twist_on_affine_lift {p D:ℕ} [NeZero p] (χ:AddChar (ZMod p) ℂ)
    (P:(ZMod p)[X]) (degree:P.natDegree≤D) (a b:ℤ) :
    ∃ F:ℝ[X],F.natDegree≤D ∧ ∀ j:ℤ,
      χ (P.eval ((a+b*j:ℤ):ZMod p))=turn (F.eval (j:ℝ)) := by
  obtain ⟨Q,dQ,mapping⟩:=original_polynomial_integer_lift P degree
  obtain ⟨θ,character⟩:=true_character_integer_turn χ
  let affine:ℝ[X]:=C (a:ℝ)+C (b:ℝ)*X
  let T:=Q.map (Int.castRingHom ℝ)
  let F:=C θ*T.comp affine
  have one:affine.natDegree≤1:=by
    apply natDegree_add_le_of_degree_le (by simp)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have dT:T.natDegree≤D:=natDegree_map_le.trans dQ
  have dF:F.natDegree≤D:=by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_comp_le.trans
    simpa using Nat.mul_le_mul dT one
  refine ⟨F,dF,?_⟩
  intro j
  have value (z:ℤ):P.eval (z:ZMod p)=((Q.eval z:ℤ):ZMod p):=by
    rw [←mapping];exact Polynomial.eval_map_apply _ _
  have realValue (z:ℤ):T.eval (z:ℝ)=((Q.eval z:ℤ):ℝ):=by
    exact Polynomial.eval_map_apply _ _
  rw [value,character]
  apply congrArg turn
  simp only [F,eval_mul,eval_C,eval_comp,affine,eval_add,eval_X]
  rw [←Int.cast_mul,←Int.cast_add,realValue]

end E138Regularity.Higher
