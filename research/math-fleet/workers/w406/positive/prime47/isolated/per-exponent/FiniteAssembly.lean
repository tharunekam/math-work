module
import Init
public section
namespace MathFleet.W406.SliceAssembly

private abbrev test (k j : Nat) : Prop := k*2+j < 6

private def protect (p : Prop) (d : Decidable p)
    (h : PLift p := by constructor; exact @of_decide_eq_true p d (by decide +kernel)) : PLift p := h
private noncomputable def c00 := protect (test 0 0) inferInstance
private noncomputable def c01 := protect (test 0 1) inferInstance
private noncomputable def c10 := protect (test 1 0) inferInstance
private noncomputable def c11 := protect (test 1 1) inferInstance
private noncomputable def c20 := protect (test 2 0) inferInstance
private noncomputable def c21 := protect (test 2 1) inferInstance
theorem joined : ∀ k : Fin 3, ∀ j : Fin 2, test k j :=
  Fin.cases
    (Fin.cases c00.down (Fin.cases c01.down (fun i => Fin.elim0 i)))
    (Fin.cases
      (Fin.cases c10.down (Fin.cases c11.down (fun i => Fin.elim0 i)))
      (Fin.cases
        (Fin.cases c20.down (Fin.cases c21.down (fun i => Fin.elim0 i)))
        (fun i => Fin.elim0 i)))

#print axioms joined
end MathFleet.W406.SliceAssembly
