import FiveGlobalOrbitNorm
import FiveClassMapBase

open scoped BigOperators nonZeroDivisors

namespace BealCM.FiveFibre

theorem pullShift_injective {k : Type*} [Field k] [CharP k 5] (c : k) (j : ZMod 5) :
    Function.Injective (pullShift c j) := wildShift_injective _ _ _

noncomputable def wildClassShift {k : Type*} [Field k] [CharP k 5] (c : k) (j : ZMod 5) :
    ClassGroup (CurveRing c)→*ClassGroup (CurveRing c) :=
  classEnd (pullShift c j) (pullShift_injective c j)

/-- The translation norm is trivial on the full geometric ideal class group:
the product of the five translates of every divisor class is one. -/
theorem wild_class_norm {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (D : ClassGroup (CurveRing c)) : (∏ j : ZMod 5, wildClassShift c j D)=1 := by
  have := geometric_curve_dedekind c
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective D
  simp_rw [wildClassShift,classEnd_integral]
  rw [← map_prod]
  let J := ∏ j : ZMod 5, mappedIdeal (pullShift c j) (pullShift_injective c j) I
  change ClassGroup.mk0 J=1
  apply (ClassGroup.mk0_eq_one_iff J.2).mpr
  have hj : (J : Ideal (CurveRing c))=orbitNorm c I := by simp [J,orbitNorm,mappedIdeal]
  obtain ⟨z,hz⟩ := all_orbit_norms_principal c I (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
  exact ⟨⟨z,hj.trans hz⟩⟩

#print axioms wild_class_norm
end BealCM.FiveFibre
