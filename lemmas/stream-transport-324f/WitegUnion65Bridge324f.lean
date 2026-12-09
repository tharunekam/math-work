import WitegBe24Inputs324f
import StreamRemainder324f

namespace WitegUnion65Bridge324f
open WitegNumericInstructions WitegNumericRemainder324f

def batch32 := WitegBe24Inputs324f.bases.zip WitegBe24Inputs324f.cells
def selected65 := (thirty ++ previousThree) ++ batch32

theorem size : (remaining selected65).length = 784 := by decide +kernel

theorem ordinary_816_iff_784
    (be24 : verify .ordinary WitegBe24Inputs324f.bases WitegBe24Inputs324f.cells = true) :
    (remaining (thirty ++ previousThree)).all (accepts .ordinary) = true ↔
      (remaining selected65).all (accepts .ordinary) = true := by
  have good : batch32.all (accepts .ordinary) = true := by
    rw [verify_zip .ordinary _ _ (by rfl)] at be24
    exact be24
  have membership (p : Nat × Nat) :
      p ∈ remaining selected65 ↔ p ∈ remaining (thirty ++ previousThree) ∧ p ∉ batch32 := by
    simp [remaining, selected65, and_assoc]
  constructor
  · intro old
    exact List.all_eq_true.mpr fun p hp =>
      List.all_eq_true.mp old p ((membership p).mp hp).1
  · intro rest
    apply List.all_eq_true.mpr
    intro p hp
    by_cases h32 : p ∈ batch32
    · exact List.all_eq_true.mp good p h32
    · exact List.all_eq_true.mp rest p ((membership p).mpr ⟨hp, h32⟩)

#print axioms ordinary_816_iff_784
#print axioms size
end WitegUnion65Bridge324f
