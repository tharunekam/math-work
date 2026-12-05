module
prelude
public import MultiplicityLayers
import Init.Omega

@[expose] public section
namespace A154258.Bits.Multiplicity

structure SixMasks where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
  six : Nat

def sixLayers (P cap : Nat) : List Nat → SixMasks
  | [] => ⟨0,0,0,0,0,0⟩
  | u::us =>
    let prev := sixLayers P cap us
    let bits := P <<< u
    ⟨prev.one ||| (bits &&& cap),
     prev.two ||| (bits &&& prev.one),
     prev.three ||| (bits &&& prev.two),
     prev.four ||| (bits &&& prev.three),
     prev.five ||| (bits &&& prev.four),
     prev.six ||| (bits &&& prev.five)⟩

theorem six_agree (P cap : Nat) (us : List Nat) :
    (layers P cap 6 us)[0] = cap ∧
    (layers P cap 6 us)[1] = (sixLayers P cap us).one ∧
    (layers P cap 6 us)[2] = (sixLayers P cap us).two ∧
    (layers P cap 6 us)[3] = (sixLayers P cap us).three ∧
    (layers P cap 6 us)[4] = (sixLayers P cap us).four ∧
    (layers P cap 6 us)[5] = (sixLayers P cap us).five ∧
    (layers P cap 6 us)[6] = (sixLayers P cap us).six := by
  induction us with
  | nil => simp [layers,sixLayers,Vector.getElem_ofFn]
  | cons u us ih =>
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := ih
    simp [layers,sixLayers,Vector.getElem_ofFn,h0,h1,h2,h3,h4,h5,h6]

end A154258.Bits.Multiplicity
#print axioms A154258.Bits.Multiplicity.six_agree
