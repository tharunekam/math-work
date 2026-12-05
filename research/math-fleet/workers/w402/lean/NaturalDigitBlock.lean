import Mathlib.Data.Nat.Basic

namespace W402

/-- Follow a binary prefix tree. Values below the alphabet size are leaves. -/
def readPrefix (tree : Array (ℕ × ℕ)) (alphabet : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, bits => (0,bits)
  | left+1, node, bits =>
    let children := tree[node]?.getD (0,0)
    let target := if bits%2 = 0 then children.1 else children.2
    if target < alphabet then (target,bits/2) else readPrefix tree alphabet left (target-alphabet) (bits/2)

def copyDigits (distance : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, out => out
  | length+1, out =>
    let next := out[out.size-distance]?.getD 0
    copyDigits distance length (out.push next)

def unpackDigitBlock (items offsets : Array (ℕ × ℕ)) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, out => out
  | count+1, bits, out =>
    let (symbol,tail) := readPrefix items 321 32 0 bits
    if symbol < 65 then unpackDigitBlock items offsets count tail (out.push symbol)
    else
      let (width,rest) := readPrefix offsets 20 32 0 tail
      let scale := 2^width
      let distance := scale+rest%scale
      unpackDigitBlock items offsets count (rest/scale) (copyDigits distance (symbol-62) out)

def digitBlockRow (items offsets : Array (ℕ × ℕ)) (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let data := unpackDigitBlock items offsets block.1 block.2 #[]
  let result := data.foldl (fun (state : ℕ × ℕ) d =>
    if d = 64 then (state.1+1,state.2)
    else if state.1 = target then (state.1,64*state.2+d)
    else state) (0,0)
  result.2

end W402
