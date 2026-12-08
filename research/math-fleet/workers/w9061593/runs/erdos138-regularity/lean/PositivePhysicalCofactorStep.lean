import ChooseIndependentOriginalCofactor
import TrueAmbientPolynomialTail

namespace E138Regularity.Higher
open Finset Matrix
open scoped BigOperators

/-- Pair a real row with a fixed physical test vector. -/
noncomputable def physicalRowEvaluation {d : ℕ} (y : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i*y i
  map_add' x z := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (a*x i)*y i)=a*(∑ i, x i*y i)
    simp only [mul_sum,mul_assoc]

/-- A point separating a new original row from the common zero space
of the old rows certifies that prepending it preserves independence. -/
theorem prepend_separated_ambient_integer_row {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (k : Fin d → ℤ) (free : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row)
    (y : Fin d → ℝ) (old : ∀ i, (∑ j, (A i j:ℝ)*y j)=0)
    (sep : (∑ j,(k j:ℝ)*y j)≠0) :
    let B : Matrix (Fin (r+1)) (Fin d) ℤ := Fin.cons k A
    LinearIndependent ℝ (B.map (Int.castRingHom ℝ)).row := by
  intro B
  let ℓ := physicalRowEvaluation y
  let oldRows := (A.map (Int.castRingHom ℝ)).row
  have vanish : Submodule.span ℝ (Set.range oldRows)≤LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (old i)
  let h := fun j => (k j:ℝ)
  have fresh : h ∉ Submodule.span ℝ (Set.range oldRows) := by
    intro mem
    exact sep (LinearMap.mem_ker.mp (vanish mem))
  have extn : (B.map (Int.castRingHom ℝ)).row=Fin.cons h oldRows := by
    funext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [extn]
  exact free.finCons fresh

/-- The cofactor can be oriented with a positive natural height. The
actual new integer row pairs to this height and all old rows still
pair to zero. Coordinates and height retain their original budgets. -/
theorem positive_original_cofactor_from_separation {r d W : ℕ}
    (A : Matrix (Fin r) (Fin d) ℤ) (k : Fin d → ℤ)
    (free : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row)
    (bound : ∀ i j, |A i j|≤(W:ℤ)) (newBound : ∀ j, |k j|≤(W:ℤ))
    (y : Fin d → ℝ) (old : ∀ i, (∑ j, (A i j:ℝ)*y j)=0)
    (sep : (∑ j,(k j:ℝ)*y j)≠0) :
    ∃ (v : Fin d → ℤ) (g : ℕ), 0<g ∧
      (g:ℤ)≤((r+1).factorial:ℤ)*(W:ℤ)^(r+1) ∧
      (∀ i, |v i|≤(r.factorial:ℤ)*(W:ℤ)^r) ∧
      (∀ i, (∑ j,A i j*v j)=0) ∧ (∑ j,k j*v j)=(g:ℤ) := by
  classical
  let B : Matrix (Fin (r+1)) (Fin d) ℤ := Fin.cons k A
  have allBound (i : Fin (r+1)) (j : Fin d) : |B i j|≤(W:ℤ) := by
    exact Fin.cases (newBound j) (fun i => bound i j) i
  have independent := prepend_separated_ambient_integer_row A k free y old sep
  obtain ⟨v,g,nz,gb,vb,vals⟩ := choose_independent_original_cofactor r d W B allBound 0 independent
  have newVal : (∑ j,k j*v j)=g := by simpa only [if_pos rfl] using vals 0
  have oldVal (i : Fin r) : (∑ j,A i j*v j)=0 := by
    simpa only [if_neg (Fin.succ_ne_zero i)] using vals i.succ
  have gp : 0<g.natAbs := Int.natAbs_pos.mpr nz
  have cap : (g.natAbs:ℤ)≤((r+1).factorial:ℤ)*(W:ℤ)^(r+1) := by
    simpa only [Int.natCast_natAbs] using gb
  by_cases positive : 0≤g
  · refine ⟨v,g.natAbs,gp,cap,vb,oldVal,?_⟩
    simpa only [Int.natCast_natAbs,abs_of_nonneg positive] using newVal
  · refine ⟨fun i => -v i,g.natAbs,gp,cap,fun i => ?_,fun i => ?_,?_⟩
    · simpa only [abs_neg] using vb i
    · simpa only [mul_neg,sum_neg_distrib,oldVal,neg_zero]
    · simp only [mul_neg,sum_neg_distrib,newVal,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge positive)]

end E138Regularity.Higher
