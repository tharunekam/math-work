module
import Init
public section
namespace MathFleet.W406.SliceAssembly

private abbrev test (k j : Nat) : Prop := k*2+j < 6

private noncomputable def c00 : PLift (test 0 0) := ⟨by decide +kernel⟩
private noncomputable def c01 : PLift (test 0 1) := ⟨by decide +kernel⟩
private noncomputable def c10 : PLift (test 1 0) := ⟨by decide +kernel⟩
private noncomputable def c11 : PLift (test 1 1) := ⟨by decide +kernel⟩
private noncomputable def c20 : PLift (test 2 0) := ⟨by decide +kernel⟩
private noncomputable def c21 : PLift (test 2 1) := ⟨by decide +kernel⟩
private theorem joined : ∀ k : Fin 3, ∀ j : Fin 2, test k j :=
  Fin.cases
    (Fin.cases c00.down (Fin.cases c01.down (fun i => Fin.elim0 i)))
    (Fin.cases
      (Fin.cases c10.down (Fin.cases c11.down (fun i => Fin.elim0 i)))
      (Fin.cases
        (Fin.cases c20.down (Fin.cases c21.down (fun i => Fin.elim0 i)))
        (fun i => Fin.elim0 i)))

#print axioms joined
end MathFleet.W406.SliceAssembly
