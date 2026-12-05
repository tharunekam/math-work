import NineExactLift
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Fintype.EquivFin

/-! Apply the core six-neighbor theorem to the native Mathlib predicates
for a commutative ring of cardinality nine and for a nonfield. -/
namespace Ramsey552.NineNativeMaximum

variable {R : Type u} [CommRing R] [Fintype R]

noncomputable def numbering (size : Fintype.card R=9) : NineRingLaws.Numbering R :=
  let e:=Fintype.equivFinOfCardEq size
  ⟨e.symm,e,e.apply_symm_apply,e.symm_apply_apply⟩

theorem lower (size:Fintype.card R=9) : NineExactLift.Feasible R 6 :=
  NineExactLift.lower (numbering size)

theorem maximum (size:Fintype.card R=9) (nf:¬IsField R) :
    NineExactLift.Feasible R 6 ∧ ∀ k,NineExactLift.Feasible R k→k≤6 := by
  letI : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply NineExactLift.maximum (numbering size)
  classical
  by_contra none
  apply nf
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  exact Classical.byContradiction (fun noinv=>none ⟨a,ha,fun b h=>noinv ⟨b,h⟩⟩)

#print axioms lower
#print axioms maximum
end Ramsey552.NineNativeMaximum
