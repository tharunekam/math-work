import QuarticPowerFreezing
import FrozenCorrelationDiscrepancy
import SignedPolynomialPhaseSelection

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhaseComponents
open scoped BigOperators

private theorem actual_turn_eq_stock_phase (t : ℝ) : turn t=E138Regularity.CubicFreezing.phase t := by
  unfold turn E138Regularity.CubicFreezing.phase
  congr 1
  push_cast
  ring

/-- A single ordinary quartic correlation on a long signed physical piece
yields a complete partition of that exact piece into long arithmetic
progressions, with absolute discrepancy at the positive threshold less
only the phase-freezing error times its own length. -/
theorem actual_quartic_piece_frozen_discrepancy (N : ℕ) (f : Fin N → ℝ)
    (bounded : ∀ j, |f j|≤1) (Q : ℝ[X]) (degree : Q.natDegree≤4) (ε : ℝ) (positive : 0<ε)
    (unit : ε≤1) (large : 2/ε≤(N:ℝ)^E138Regularity.CubicFreezing.powerBudget 4) :
    ∃ (I : Type) (_ : Fintype I) (b r len : I → ℕ)
      (cover : ((i : I) × Fin (len i)) ≃ Fin N),
      (∀ i, 0<r i ∧ 0<len i ∧ (N:ℝ)^E138Regularity.CubicFreezing.powerBudget 4≤(len i:ℝ)) ∧
      (∀ i j, (cover ⟨i,j⟩).val=b i+j.val*r i) ∧
      ‖∑ x : Fin N, (f x:ℂ)*turn (Q.eval (x.val:ℝ))‖≤
        (∑ i, |∑ j : Fin (len i), f (cover ⟨i,j⟩)|)+ε*(N:ℝ) := by
  classical
  obtain ⟨I,inst,b,r,len,good,inside,onto,unique⟩ := freeze_quartic Q degree ε positive unit N large
  letI : Fintype I := inst
  let loc (p : (i : I) × Fin (len i)) : Fin N :=
    ⟨b p.1+p.2.val*r p.1,inside p.1 p.2.val p.2.isLt⟩
  have bij : Function.Bijective loc := by
    constructor
    · rintro ⟨i,j⟩ ⟨t,k⟩ eq
      obtain ⟨row,ind⟩ := unique i t j.val k.val j.isLt k.isLt (congrArg Fin.val eq)
      subst t
      have elem : j=k := Fin.ext ind
      subst k
      rfl
    · intro x
      obtain ⟨i,j,hj,same⟩ := onto x.val x.isLt
      exact ⟨⟨i,⟨j,hj⟩⟩,Fin.ext same⟩
  let cover := Equiv.ofBijective loc bij
  choose w norm oscillation using fun i => (good i).2.2.2
  have osc (i : I) (j : Fin (len i)) : ‖turn (Q.eval ((cover ⟨i,j⟩).val:ℝ))-w i‖≤ε := by
    rw [actual_turn_eq_stock_phase]
    exact oscillation i j.val j.isLt
  refine ⟨I,inst,b,r,len,cover,fun i => ⟨(good i).1,(good i).2.1,(good i).2.2.1⟩,fun _ _ => rfl,?_⟩
  simpa only [Fintype.card_fin] using OMA.FrozenDiscrepancy.frozen_refinement cover f bounded
    (fun x => turn (Q.eval (x.val:ℝ))) w norm positive.le osc

end E138Regularity.Higher
