import FleetHelpers.FourCoverProgram

noncomputable section
namespace FleetHelpers.FourCoverProgram
open Finset CopositiveFaces WeakBipartiteFour WeakBipartiteFourGraph

def allowed (i j : Index) : Prop := i=j ∨ coeff i j≤0 ∨ (coeff i j)^2<coeff i i*coeff j j
instance (i j : Index) : Decidable (allowed i j) := by unfold allowed; infer_instance

theorem real_allowed (i j : Index) (h : CopositiveLegal.compatiblePair matrix i j) :
    allowed i j := by
  rcases h with eq|np|pos
  · exact Or.inl eq
  · exact Or.inr (Or.inl (by change (coeff i j:ℝ)≤0 at np; exact_mod_cast np))
  · right; right
    change (coeff i j:ℝ)^2<(coeff i i:ℝ)*(coeff j j:ℝ) at pos
    exact_mod_cast pos

theorem face (s child : Nat) (i : Index)
    (included : ∀ j : Index,s.testBit j.val=true→j≠i→child.testBit j.val=true)
    (ok : Pos child) : nonnegative matrix ((members s).erase i) := by
  apply CopositiveFaces.smaller _ ok
  intro j hj
  have m := mem_erase.mp hj
  exact mem_filter.mpr ⟨mem_univ _,included j (mem_filter.mp m.2).2 m.1⟩

theorem cover (s absent present : Nat) (i : Index)
    (left : ∀ j : Index,s.testBit j.val=true→j≠i→absent.testBit j.val=true)
    (right : ∀ j : Index,s.testBit j.val=true→allowed i j→present.testBit j.val=true)
    (h1 : Cov absent) (h2 : Cov present) : Cov s := by
  apply CopositiveLegal.branch matrix (members s) (members present) i _ _ h2
  · intro j hj hp
    exact mem_filter.mpr ⟨mem_univ _,right j (mem_filter.mp hj).2 (real_allowed i j hp)⟩
  · apply CopositiveLegal.smaller _ h1
    intro j hj
    have m := mem_erase.mp hj
    exact mem_filter.mpr ⟨mem_univ _,left j (mem_filter.mp m.2).2 m.1⟩

theorem pos_image (s t : Nat) (p : Equiv.Perm Index) (inv : ∀ i j,matrix (p i) (p j)=matrix i j)
    (ok : Pos t) (incl : ∀ i : Index,s.testBit i.val=true→t.testBit (p i).val=true) : Pos s := by
  apply CopositiveCoverage.transport matrix p.symm _ (members s) (members t) _ ok
  · intro i j
    simpa only [Equiv.apply_symm_apply] using (inv (p.symm i) (p.symm j)).symm
  · intro i hi
    have h := incl (p.symm i) (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [Equiv.apply_symm_apply] using h⟩

theorem cov_image (s t : Nat) (p : Equiv.Perm Index) (inv : ∀ i j,matrix (p i) (p j)=matrix i j)
    (ok : Cov t) (incl : ∀ i : Index,s.testBit i.val=true→t.testBit (p i).val=true) : Cov s := by
  apply CopositiveLegal.transport matrix p.symm _ (members s) (members t) _ ok
  · intro i j
    simpa only [Equiv.apply_symm_apply] using (inv (p.symm i) (p.symm j)).symm
  · intro i hi
    have h := incl (p.symm i) (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [Equiv.apply_symm_apply] using h⟩

end FleetHelpers.FourCoverProgram
