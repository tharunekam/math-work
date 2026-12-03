import assembly.FiniteEquivalence
import generic.PencilBridge
import pencils.PencilComponents

namespace MobiusAlignment

open OMA.S_arxiv_2402_00648

noncomputable def discardEmptyRight (α β : Type*) [IsEmpty β] : (α ⊕ β) ≃ α where
  toFun := Sum.elim id isEmptyElim
  invFun := Sum.inl
  left_inv := by intro z; cases z with | inl a => rfl | inr b => exact isEmptyElim b
  right_inv := by intro a; rfl

noncomputable def criticalEquivFin {n : ℕ} (hn : 4 ≤ n) (x y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (x i : ℂ)) (fun i => (y i : ℂ)))
    (ha : MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0) :
    {m : Fin 4 → ℂ // IsCritical x y m} ≃ Fin (3 * n - 8) := by
  letI : IsEmpty {p : ℂ × ℂ // coordAffineEquations x y p.1 p.2} :=
    ⟨fun p => noAffine_of_affineFactor_eval_ne_zero ha p.1.1 p.1.2 p.2⟩
  exact (coordCriticalEquiv x y).trans <|
    (discardEmptyRight _ _).trans <|
      (finiteCriticalEquivRoots hn x y hr).trans <|
        (evalZeroEquivFin _ hr.1.2.1).trans (finCongr hr.1.1)

end MobiusAlignment

open MobiusAlignment

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00648.main := by
  intro n hn
  obtain ⟨p, hp, hgood⟩ := exists_real_certificate_of_witness hn
    (exists_regularCriticalData n hn)
  refine ⟨p * affineFactor n, mul_ne_zero hp (affineFactor_ne_zero hn), ?_⟩
  intro x y hxy _hx
  have hprod : MvPolynomial.eval (Sum.elim x y) p ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) (affineFactor n) ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using hxy
  exact ⟨criticalEquivFin hn x y (hgood x y hprod.1) hprod.2⟩
