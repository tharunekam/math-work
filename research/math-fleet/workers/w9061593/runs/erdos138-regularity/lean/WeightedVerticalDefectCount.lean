import CubicInverseCore

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open OMA.AP4Counting

/-- Select one *existing* point over every first coordinate. The original
set may have many different outputs on each fiber. -/
theorem representatives_of_projection {G H : Type*} (C : Finset (G × H)) :
    ∃ R : Finset (G × H), R ⊆ C ∧ Set.InjOn Prod.fst (R : Set (G × H)) ∧
      R.card=(C.image Prod.fst).card := by
  classical
  let A := C.image Prod.fst
  let pick (x : A) : G × H := Classical.choose (mem_image.mp x.property)
  have chosen (x : A) : pick x ∈ C ∧ (pick x).1=x.val :=
    Classical.choose_spec (mem_image.mp x.property)
  let R := univ.image pick
  have inj : Function.Injective pick := by
    intro x y eq
    exact Subtype.ext ((chosen x).2.symm.trans ((congrArg Prod.fst eq).trans (chosen y).2))
  refine ⟨R,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (chosen i).1
  · intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have same : i=j := Subtype.ext ((chosen i).2.symm.trans (e.trans (chosen j).2))
    exact congrArg pick same
  · simp [R,card_image_of_injective _ inj,A]

/-- The vertical defect set of a genuine multivalued core is controlled by
its small difference and its actual projection, without a lower bound on
the smallest individual output weight. At order six this is K^14. -/
theorem multivalued_vertical_defect_bound {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [dg : DecidableEq G] [dh : DecidableEq H] (C : Finset (G × H)) (nonempty : C.Nonempty)
    (K : ℚ≥0) (small : ((C-C).card:ℚ≥0) ≤ K*(C.card:ℚ≥0))
    (projection : (C.card:ℚ≥0) ≤ K*((C.image Prod.fst).card:ℚ≥0)) (q : ℕ) :
    ((horizontalFiber (q • C - q • C) 0).card:ℚ≥0) ≤ K^(q+q+2) := by
  have sameG : dg=Classical.decEq G := Subsingleton.elim _ _
  have sameH : dh=Classical.decEq H := Subsingleton.elim _ _
  subst dg
  subst dh
  classical
  obtain ⟨R,sub,inj,card⟩ := representatives_of_projection C
  let F := q • C - q • C
  have cpos : 0 < (C.card:ℚ≥0) := by exact_mod_cast nonempty.card_pos
  have apos : 0 < ((C.image Prod.fst).card:ℚ≥0) := by exact_mod_cast (nonempty.image Prod.fst).card_pos
  have grow := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub nonempty C (q+1) q
  have expo : q+1+q=q+q+1 := by omega
  rw [expo] at grow
  have adj : C+F=(q+1) • C-q • C := by
    simp only [F,succ_nsmul,add_comm (q • C) C,add_sub_assoc]
  have total : ((C+F).card:ℚ≥0) ≤ K^(q+q+1)*(C.card:ℚ≥0) := by
    rw [adj]
    exact grow.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ cpos).mpr small) _) (by positivity))
  have lb : (R.card:ℚ≥0)*((horizontalFiber F 0).card:ℚ≥0) ≤ ((C+F).card:ℚ≥0) := by
    have mono : R+F ⊆ C+F := Finset.add_subset_add sub Subset.rfl
    have b : (R.card:ℚ≥0)*((horizontalFiber F 0).card:ℚ≥0) ≤ ((R+F).card:ℚ≥0) := by
      exact_mod_cast graph_mul_verticalFiber_card R F inj
    exact b.trans (by exact_mod_cast card_le_card mono)
  rw [card] at lb
  apply (mul_le_mul_iff_left₀ apos).mp
  calc
    _ = ((C.image Prod.fst).card:ℚ≥0)*((horizontalFiber F 0).card:ℚ≥0) := mul_comm _ _
    _ ≤ _ := lb.trans total
    _ ≤ K^(q+q+1)*(K*((C.image Prod.fst).card:ℚ≥0)) :=
      mul_le_mul_of_nonneg_left projection (by positivity)
    _ = _ := by rw [show q+q+2=(q+q+1)+1 by omega,pow_succ]; ring

end E138Regularity.PhysicalProbeSampling
