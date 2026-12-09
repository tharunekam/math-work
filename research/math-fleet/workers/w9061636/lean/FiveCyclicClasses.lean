import FiveProjectivePicZero
import FiveInfinityValuation
import FiveRationalPrincipalDivisor

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre

theorem canonical_complete_principal {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (z : (FractionRing (CurveRing c))ˣ) :
    letI := geometric_curve_dedekind c
    infinityPlace c z = ((-(finiteDivisorDegree (toPrincipalIdeal _ _ z)).toAdd:ℤ):WithTop ℤ) := by
  haveI := geometric_curve_dedekind c
  obtain ⟨hc,hx,hy⟩ := infinityPlace_coordinates c
  exact infinity_on_every_principal c (infinityPlace c) hc hx hy z

theorem classEnd_comp {R : Type*} [CommRing R] [IsDedekindDomain R]
    (f g : R→+*R) (hf : Function.Injective f) (hg : Function.Injective g) (D : ClassGroup R) :
    classEnd g hg (classEnd f hf D)=classEnd (g.comp f) (hg.comp hf) D := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective D
  rw [classEnd_integral,classEnd_integral,classEnd_integral]
  congr 1
  apply Subtype.ext
  exact Ideal.map_map

theorem classEnd_id {R : Type*} [CommRing R] [IsDedekindDomain R] (D : ClassGroup R) :
    classEnd (RingHom.id R) Function.injective_id D=D := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective D
  rw [classEnd_integral]
  congr 1
  apply Subtype.ext
  exact Ideal.map_id

private theorem shift_comp {k : Type*} [Field k] [CharP k 5] (c : k) (j l : ZMod 5) :
    (pullShift c j).comp (pullShift c l)=pullShift c (j+l) := by
  ext a : 1
  simp only [RingHom.comp_apply,pullShift,map_add,neg_add]
  exact wildShift_add _ _ _ _ _ _ _

private theorem shift_id {k : Type*} [Field k] [CharP k 5] (c : k) :
    pullShift c 0=RingHom.id _ := by
  ext a : 1
  simp only [pullShift,map_zero,neg_zero,RingHom.id_apply]
  exact wildShift_zero _ _

theorem classShift_add {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k] (c : k)
    (j l : ZMod 5) (D : ClassGroup (CurveRing c)) :
    wildClassShift c j (wildClassShift c l D)=wildClassShift c (j+l) D := by
  haveI := geometric_curve_dedekind c
  unfold wildClassShift
  rw [classEnd_comp,shift_comp]

theorem classShift_zero {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k] (c : k)
    (D : ClassGroup (CurveRing c)) : wildClassShift c 0 D=D := by
  haveI := geometric_curve_dedekind c
  unfold wildClassShift
  rw [shift_id,classEnd_id]

/-- The point-ideal norm is the geometric series in the single generator
T, as an identity on the entire class group. -/
theorem cyclic_five_class_identity {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (D : ClassGroup (CurveRing c)) :
    let T := wildClassShift c 1
    T (T (T (T D)))*T (T (T D))*T (T D)*T D*D=1 := by
  have powers (n : ℕ) : ((wildClassShift c 1)^[n]) D=wildClassShift c n D := by
    induction n with
    | zero => simp [classShift_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,classShift_add,Nat.cast_succ,add_comm]
  have h := wild_class_norm c D
  change (∏ j : Fin 5, wildClassShift c (show ZMod 5 from j) D)=1 at h
  have ex : (∏ j : Fin 5, wildClassShift c (show ZMod 5 from j) D)=
      wildClassShift c 0 D*(wildClassShift c 1 D*(wildClassShift c 2 D*
      (wildClassShift c 3 D*wildClassShift c 4 D))) := by
    simp [Fin.prod_univ_succ]
  rw [ex,classShift_zero] at h
  dsimp only
  calc
    _ = ((wildClassShift c 1)^[4]) D*((wildClassShift c 1)^[3]) D*
      ((wildClassShift c 1)^[2]) D*wildClassShift c 1 D*D := rfl
    _ = 1 := by rw [powers,powers,powers]; convert h using 1 <;> ac_rfl

/-- Every geometric coefficient c admits a reflecting shift, and i=2 is
already a fourth root of unity in the prime field. -/
theorem reflection_parameters {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k] (c : k) :
    ∃ r : k, r^5-r= -2*c ∧ (2:k)^2= -1 := by
  have d : (branchPolynomial (2*c)).degree≠0 := by
    intro h
    have := Polynomial.natDegree_eq_of_degree_eq_some h
    have hd := branch_degree (2*c)
    omega
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (branchPolynomial (2*c)) d
  have h₅ : (5:k)=0 := CharP.cast_eq_zero k 5
  simp [Polynomial.IsRoot,branchPolynomial] at hr
  exact ⟨r,by linear_combination hr,by linear_combination h₅⟩

#print axioms canonical_complete_principal
#print axioms cyclic_five_class_identity
#print axioms reflection_parameters
end BealCM.FiveFibre
