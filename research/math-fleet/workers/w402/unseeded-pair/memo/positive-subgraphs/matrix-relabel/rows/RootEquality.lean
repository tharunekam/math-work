import SymmetricRows
import RootHeader

namespace W402.RootProbe
open W402.RootTables

def pair (bits x y : Nat) := bits ||| (2^(22*(x%22)+(y%22))) ||| (2^(22*(y%22)+(x%22)))

def addPairs (start : Nat) : Nat → Nat → Nat
  | 0, bits => bits
  | k+1, bits => addPairs start k (pair bits (byte oldRoots (start+2*k)) (byte oldRoots (start+2*k+1)))

def shapeAt (unit : Nat) := ((oldHeader unit) >>> 17) &&& 16383

def priorBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, unit =>
    let shape := shapeAt unit
    match varint oldRoots 10 (shape+1) with
    | none => 0
    | some (delta, after) =>
      let previous := if delta=0 then 0 else priorBits fuel (unit+delta)
      addPairs (after+1) (byte oldRoots after) previous

def upperRow (header vertex : Nat) : Nat :=
  let descriptor := (0x93ad049964a48ae9205468d28444f322108f4fcc2a759e636cde97f6389e2ae3cd1f156738542bc180fc050550161a00506c0101400001 >>> (21*vertex)) &&& 2097151
  let width := descriptor &&& 7
  let offset := (descriptor >>> 3) &&& 127
  let code := (header >>> offset) &&& ((1 <<< width)-1)
  let entry := byte upperRows (12624 + (descriptor >>> 10) + code)
  bitsAt upperRows (105720 + 21*entry) 21

def rowsAgree (unit : Nat) : Bool :=
  let header := bitsAt upperRows (95*unit) 95
  let expectedOrder := min 21 (byte oldRoots (shapeAt unit))
  let expectedBits := priorBits 11 unit
  decide (expectedOrder = min 21 (header &&& 31) ∧
    expectedBits = W402.SymmetricRows.assemble (upperRow (header >>> 5)) 21)

end W402.RootProbe
