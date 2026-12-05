import UniversalRingBound
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Fintype.EquivFin

namespace Ramsey552.RingCoreNative
variable {R : Type u} [CommRing R] [Fintype R]

noncomputable def numbering : PrincipalColors.Numbering R (Fintype.card R) :=
  let e:=Fintype.equivFin R
  ⟨e.symm,e,e.apply_symm_apply,e.symm_apply_apply⟩

private theorem nonunit [Nontrivial R] (bad:¬IsField R) : UniversalRingBound.Nonfield R := by
  classical
  by_contra none
  apply bad
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  exact Classical.byContradiction (fun noinv=>none ⟨a,ha,fun b h=>noinv ⟨b,h⟩⟩)

theorem upper (bad:¬IsField R) :
    (∀ k,UniversalRingBound.Feasible R (Fintype.card R) k →
      k ≤ (if Fintype.card R=9 then 6 else Fintype.card R/2+1)) ∧
    (Fintype.card R=9→UniversalRingBound.Feasible R (Fintype.card R) 6) := by
  apply UniversalRingBound.all_nonfields numbering
  by_cases trivial:(1:R)=0
  · exact Or.inl trivial
  · letI : Nontrivial R := ⟨⟨1,0,trivial⟩⟩
    exact Or.inr (nonunit bad)

#print axioms upper
end Ramsey552.RingCoreNative
