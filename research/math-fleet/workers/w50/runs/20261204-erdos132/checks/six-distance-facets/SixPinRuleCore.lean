import PackedSubword

namespace Erdos132.SixPinRules
open Erdos132.PackedSubword (entry singles pairs)
open Erdos132.ReflectedPattern (digit)

def spoke (raw i : Nat) : Nat := raw / 5^i % 5

def hue (base raw i j : Nat) : Nat :=
  if i=6 then spoke raw j else if j=6 then spoke raw i else digit 6 base i j

structure Rule where
  mask : Nat
  pad : Nat
  order : Nat
  palette : Nat
  word : Nat
  sites : Nat
  colors : Nat

def Rule.matches (r : Rule) (raw : Nat) : Bool :=
  (List.range 6).all fun i => !r.mask.testBit i || decide (spoke raw i=spoke r.pad i)

def Rule.valid (r : Rule) (base : Nat) : Bool :=
  singles r.order (fun i=>decide (entry r.sites i<7)) &&
  (singles r.order (fun i=>decide (entry r.sites i=6) || r.mask.testBit (entry r.sites i)) &&
  (pairs r.order (fun i j=>decide (entry r.sites i≠entry r.sites j)) &&
  (singles r.palette (fun c=>decide (entry r.colors c<5)) &&
  (pairs r.palette (fun a b=>decide (entry r.colors a≠entry r.colors b)) &&
   pairs r.order (fun i j=>decide (hue base r.pad (entry r.sites i) (entry r.sites j)%5=
     entry r.colors (digit r.order r.word i j%r.palette)))))))

theorem matched_at (r : Rule) {raw i : Nat} (matched : r.matches raw=true)
    (small : i<6) (chosen : r.mask.testBit i=true) : spoke raw i=spoke r.pad i := by
  have observed:=List.all_eq_true.mp matched i (List.mem_range.mpr small)
  simpa only [chosen,Bool.not_true,Bool.false_or,decide_eq_true_eq] using observed

end Erdos132.SixPinRules
#print axioms Erdos132.SixPinRules.matched_at
