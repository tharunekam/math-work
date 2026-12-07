module
prelude
public import NineSeparationPage00
public import NineSeparationPage01
public import NineSeparationPage02
public import NineSeparationPage03
public import NineSeparationPage04
public import NineSeparationPage05
public import NineSeparationPage06
public import NineSeparationPage07
public import NineSeparationPage08
public import NineSeparationPage09
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

private theorem every_chart : NineSeeds.words.all chartTest = true := by
  have parts : NineSeeds.words = group00 ++ group01 ++ group02 ++ group03 ++ group04 ++ group05 ++ group06 ++ group07 ++ group08 ++ group09 := by rfl
  rw [parts]
  simp only [List.all_append,checked00,checked01,checked02,checked03,checked04,checked05,checked06,checked07,checked08,checked09,Bool.true_and]

theorem all_separated {w : Nat} (hw : w ∈ NineSeeds.words) (x y : Nat) (hx : x<9)
    (hy : y<9) (lt : x<y) (v : Frame Nat) (hv : NineSeeds.valid v)
    (xout : v.Avoids x) (yout : v.Avoids y) (hs : admissible (shape (NineSeeds.edge w) v)) :
    ¬ (∀ z ∈ vertices v, NineSeeds.edge w x z = NineSeeds.edge w y z) :=
  separates (List.all_eq_true.mp every_chart w hw) x y hx hy lt v hv xout yout hs

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.all_separated
