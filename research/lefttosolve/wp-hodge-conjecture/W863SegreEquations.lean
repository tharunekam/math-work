import W863SegreFactors

/-! Homogeneous equations for products of arbitrary projective linear subspaces
inside the registered Segre ambient space. Quadrics impose decomposability and
linear equations impose the column and row annihilators. -/

namespace W863SegreEquations

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus W863SegreFactors
open scoped BigOperators

variable {a b : ℕ}

abbrev PolynomialRing (a b : ℕ) := MvPolynomial (Fin (dim a b + 1)) ℂ

noncomputable def minorPoly (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) : PolynomialRing a b :=
  MvPolynomial.X (index a b (i, j)) * MvPolynomial.X (index a b (i', j')) -
    MvPolynomial.X (index a b (i, j')) * MvPolynomial.X (index a b (i', j))

noncomputable def colPoly (f : Module.Dual ℂ (Coordinates a)) (j : Fin (b + 1)) : PolynomialRing a b :=
  ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X (index a b (i, j))

noncomputable def rowPoly (f : Module.Dual ℂ (Coordinates b)) (i : Fin (a + 1)) : PolynomialRing a b :=
  ∑ j, MvPolynomial.C (f (Pi.single j 1)) * MvPolynomial.X (index a b (i, j))

theorem minor_homogeneous (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) :
    (minorPoly i i' j j').IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
    ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))

theorem col_homogeneous (f : Module.Dual ℂ (Coordinates a)) (j : Fin (b + 1)) :
    (colPoly f j).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem row_homogeneous (f : Module.Dual ℂ (Coordinates b)) (i : Fin (a + 1)) :
    (rowPoly f i).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem eval_minor (u : Coordinates (dim a b)) (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) :
    MvPolynomial.eval u (minorPoly i i' j j') =
      entry u i j * entry u i' j' - entry u i j' * entry u i' j := by
  simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X, entry]

theorem eval_col (u : Coordinates (dim a b)) (f : Module.Dual ℂ (Coordinates a)) (j : Fin (b + 1)) :
    MvPolynomial.eval u (colPoly f j) = f (col u j) := by
  simpa only [colPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, col, entry]
    using linear_expansion f (col u j)

theorem eval_row (u : Coordinates (dim a b)) (f : Module.Dual ℂ (Coordinates b)) (i : Fin (a + 1)) :
    MvPolynomial.eval u (rowPoly f i) = f (row u i) := by
  simpa only [rowPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, row, entry]
    using linear_expansion f (row u i)

def equations (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b)) :
    Set (PolynomialRing a b) :=
  {q | (∃ i i' j j', q = minorPoly i i' j j') ∨
    (∃ f ∈ W.dualAnnihilator, ∃ j, q = colPoly f j) ∨
      ∃ g ∈ V.dualAnnihilator, ∃ i, q = rowPoly g i}

theorem eval_all_iff (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b))
    (u : Coordinates (dim a b)) :
    (∀ q ∈ equations W V, MvPolynomial.eval u q = 0) ↔
      rankOneEquations u ∧ (∀ j, col u j ∈ W) ∧ ∀ i, row u i ∈ V := by
  constructor
  · intro h
    refine ⟨fun i i' j j' => ?_, fun j => ?_, fun i => ?_⟩
    · apply sub_eq_zero.mp
      exact (eval_minor u i i' j j').symm.trans (h _ (Or.inl ⟨i, i', j, j', rfl⟩))
    · rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W)]
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro f hf
      exact (eval_col u f j).symm.trans (h _ (Or.inr (Or.inl ⟨f, hf, j, rfl⟩)))
    · rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V)]
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro f hf
      exact (eval_row u f i).symm.trans (h _ (Or.inr (Or.inr ⟨f, hf, i, rfl⟩)))
  · rintro ⟨hm, hw, hv⟩ q (⟨i, i', j, j', rfl⟩ | ⟨f, hf, j, rfl⟩ | ⟨f, hf, i, rfl⟩)
    · exact (eval_minor u i i' j j').trans (sub_eq_zero.mpr (hm i i' j j'))
    · exact (eval_col u f j).trans ((Submodule.mem_dualAnnihilator f).mp hf _ (hw j))
    · exact (eval_row u f i).trans ((Submodule.mem_dualAnnihilator f).mp hf _ (hv i))

/-- The Segre product of any two projective linear subspaces is projectively algebraic. -/
theorem projAlg_image (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b)) :
    ProjAlg (dim a b) (W863SegreProduct.image (projectivize W) (projectivize V)) := by
  refine ⟨equations W V, ?_, ?_⟩
  · rintro q (⟨i, i', j, j', rfl⟩ | ⟨f, _, j, rfl⟩ | ⟨f, _, i, rfl⟩)
    · exact ⟨2, minor_homogeneous i i' j j'⟩
    · exact ⟨1, col_homogeneous f j⟩
    · exact ⟨1, row_homogeneous f i⟩
  · intro M
    constructor
    · rintro ⟨x, ⟨z, hzW, hz, hx⟩, y, ⟨w, hwV, hw, hy⟩, hM⟩
      subst x
      subst y
      refine ⟨tensor z w, tensor_ne_zero hz hw, (projPt_tensor z w).trans hM, ?_⟩
      exact (eval_all_iff W V _).mpr
        ((factors_iff W V _ (tensor_ne_zero hz hw)).mp ⟨z, hzW, hz, w, hwV, hw, rfl⟩)
    · rintro ⟨u, hu, hM, hE⟩
      obtain ⟨z, hzW, hz, w, hwV, hw, he⟩ :=
        (factors_iff W V u hu).mpr ((eval_all_iff W V u).mp hE)
      refine ⟨projPt z, ⟨z, hzW, hz, rfl⟩, projPt w, ⟨w, hwV, hw, rfl⟩, ?_⟩
      exact (projPt_tensor z w).symm.trans ((congrArg projPt he).trans hM)

end W863SegreEquations
