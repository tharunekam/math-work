module

public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace A154258.Bits.Multiplicity

structure Marks where
  one : Nat
  two : Nat
  three : Nat

def marks (P : Nat) : List Nat → Marks
  | [] => ⟨0,0,0⟩
  | u :: us =>
    let m := marks P us
    let s := P <<< u
    ⟨s ||| m.one, (s &&& m.one) ||| m.two, (s &&& m.two) ||| m.three⟩

end A154258.Bits.Multiplicity
