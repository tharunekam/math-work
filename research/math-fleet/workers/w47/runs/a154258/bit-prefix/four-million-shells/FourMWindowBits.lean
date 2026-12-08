module

public import Init.Data.Nat.Bitwise.Lemmas
@[expose] public section
namespace A154258.Bits.Windows
structure Counts where
  one : Nat
  two : Nat
  three : Nat

def stepBits (value : Nat) (m : Counts) : Counts :=
  ⟨value ||| m.one, (value &&& m.one) ||| m.two, (value &&& m.two) ||| m.three⟩

def windowBits (P base width u : Nat) : Nat :=
  if base + width ≤ u then 0
  else if u ≤ base then (P >>> (base-u)) % 2^width
  else ((P % 2^width) <<< (u-base)) % 2^width

def windowMarks (P base width : Nat) (us : List Nat) : Counts :=
  us.reverse.foldl (fun m u => stepBits (windowBits P base width u) m) ⟨0,0,0⟩
end A154258.Bits.Windows
