import RingColors
import Mathlib.Data.ZMod.Basic

namespace Ramsey552.RingColorsExamples
open RingColors

theorem residues_four : HasColors (ZMod 4) := by
  apply of_nonunit (2 : ZMod 4) (by decide)
  intro unit
  obtain ⟨b,hb⟩ := unit.exists_right_inv
  exact (by decide : ∀ x : ZMod 4, (2 : ZMod 4)*x≠1) b hb

theorem product_two_two : HasColors (ZMod 2 × ZMod 2) := by
  apply of_nonunit ((0,1) : ZMod 2 × ZMod 2) (by decide)
  intro unit
  obtain ⟨b,hb⟩ := unit.exists_right_inv
  have eq := congrArg (fun x : ZMod 2 × ZMod 2 => x.1) hb
  change (0:ZMod 2)*b.1=1 at eq
  exact zero_ne_one (by simpa only [zero_mul] using eq)

theorem product_two_three : HasColors (ZMod 2 × ZMod 3) := by
  apply of_nonunit ((0,1) : ZMod 2 × ZMod 3) (by decide)
  intro unit
  obtain ⟨b,hb⟩ := unit.exists_right_inv
  have eq := congrArg (fun x : ZMod 2 × ZMod 3 => x.1) hb
  change (0:ZMod 2)*b.1=1 at eq
  exact zero_ne_one (by simpa only [zero_mul] using eq)

#print axioms residues_four
#print axioms product_two_two
#print axioms product_two_three
end Ramsey552.RingColorsExamples
