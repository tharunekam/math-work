prelude
import Init.Data.Array.Basic
import Init.Data.List.Range
import Init.Data.List.Erase
import Init.Data.Nat.Bitwise.Basic
import Init.Tactics
import W138LookupAnchors
import W138LookupOffsets
import W138LookupLearned
namespace W93Proof
noncomputable def unroll (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x <= 1 then [] else (x % (2^w)) :: unroll w n (x / (2^w))
noncomputable def rice (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, x, prev =>
    if x <= 1 then [] else
    let z := ((x ^^^ (x-1))+1).log2-1
    let u := x >>> (z+1)
    let v := prev + (z <<< w) + u % (2^w)
    v :: rice w n (u >>> w) (v+1)
noncomputable def decodeRice (fuel x : Nat) := rice (x % 16) fuel (x / 16) 0
noncomputable def residuals (w : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | n+1, x, prev =>
    if x <= 1 then [] else
    let z := ((x ^^^ (x-1))+1).log2-1
    let u := x >>> (z+1)
    let v := (z <<< w) + u % (2^w)
    let p := prev.headD 0
    let s := if v % 2 = 0 then p + v/2 else p-(v/2+1)
    s :: residuals w n (u >>> w) prev.tail
noncomputable def inputPart (group : Nat) : Nat → List Nat
  | 0 => unroll 11 4 (lARead group)
  | n+1 =>
    let x := lDRead (group*3+n)
    residuals (x%16) 4 (x/16) (inputPart group n)
noncomputable def db (i : Nat) := if i < 8964 then inputPart (i / 4) (i % 4) else decodeRice 29 (learnRead (i-8964))
noncomputable def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

end W93Proof
