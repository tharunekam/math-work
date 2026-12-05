import FleetHelpers.MultipartiteOrientation

noncomputable section
namespace FleetHelpers.MultipartiteAdmissible
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry)
variable {I B : Type*}

def Valid (A : I → I → I → ℝ) : Prop :=
  ∀ i j k z, ¬(A i j k=1 ∧ A i j z=1 ∧ A i k z=1 ∧ A j k z=1)

/-- An alternating directed square would make each one of its four
three-point restrictions an accepted face. -/
theorem square_free (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (valid : Valid (entry c r)) : MultipartiteOrder.SquareFree c r := by
  classical
  intro i j k z ik jz ij jk kz zi
  have diff : c i≠c j := fun h=>inside h ij
  have nji := asym ij
  have nkj := asym jk
  have nzk := asym kz
  have niz := asym zi
  have nki := inside ik.symm
  have nik := inside ik
  have nzj := inside jz.symm
  have njz := inside jz
  apply valid i j k z
  refine ⟨?_,?_,?_,?_⟩ <;> unfold BlockOrientation.entry flag <;> apply if_pos <;> grind

variable [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- Under the original no-four-colour-positions admissibility condition,
every complete multipartite template of this form has density at most 5/9. -/
theorem upper (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (valid : Valid (entry c r))
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) : score (entry c r) x≤5/9 :=
  MultipartiteOrientation.upper c r asym inside across (square_free c r asym inside valid) x xn hx

theorem dominated (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (A : I → I → I → ℝ) (sub : ∀ i j k,A i j k≤entry c r i j k)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) : score A x≤5/9 := by
  apply le_trans _ (MultipartiteOrientation.upper c r asym inside across free x xn hx)
  exact sum_le_sum fun i _=>sum_le_sum fun j _=>sum_le_sum fun k _=>
    mul_le_mul_of_nonneg_left (sub i j k) (mul_nonneg (mul_nonneg (xn i) (xn j)) (xn k))

#print axioms square_free
#print axioms upper
#print axioms dominated
end FleetHelpers.MultipartiteAdmissible
