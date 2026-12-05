import RuleOrdinal
namespace W40FastOrdinal

def table : Nat → Nat
  | 0 => 0x10001000100010001000100010001000100010001000100010001000100010001
  | 1 => 0x10000f000e000d000c000b000a0009000800070006000500040003000200010000
  | 2 => 0x780069005b004e00420037002d0024001c0015000f000a00060003000100000000
  | 3 => 0x23001c7016c011e00dc00a500780054003800230014000a00040001000000000000
  | 4 => 0x71c055503e902cb01ef014a00d2007e00460023000f000500010000000000000000
  | 5 => 0x11100bbb07d20507031801ce00fc007e003800150006000100000000000000000000
  | 6 => 0x1f48138d0bbb06b4039c01ce00d20054001c00070001000000000000000000000000
  | _ => 0

def lane (packed i : Nat) := (packed >>> (16*i)) % 65536
def spread : Nat := 0x1000100010001000100010001000100010001000100010001000100010001
def guards : Nat := spread <<< 15

/-- Decode the combinatorial number system, with all sixteen binomial thresholds compared at once. -/
def emit (last : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,r =>
    let bin := table (k+1)
    let active := ((r ||| 32768)*spread - (bin % (2^256))) &&& guards
    let point := active.log2 >>> 4
    (last-point) ||| (emit last k (r-lane bin point) <<< 4)

def combination (n p k i : Nat) := emit (p+n-1) k (lane (table k) n-1-i)
end W40FastOrdinal

namespace W40FastOrdinal
def byGap : Nat :=
  0x96a0738056f040102e10203015c00e2008c0052002d0017000b000500020000
def byLeft : Nat :=
  0x2268226622612256223f221221c0213420521ef61cf31a12161110a2096a0000

def boundary (table i : Nat) : Nat := (table >>> (16*i)) % 65536

def segment (table r : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if r < boundary table (i+1) then i else segment table r f (i+1)

def pairRule (r : Nat) : Nat :=
  let a := segment byLeft r 14 0
  let withinLeft := r - boundary byLeft a
  let gap := segment byGap withinLeft 14 0
  let j := withinLeft - boundary byGap gap
  let b := a + gap + 1
  let pack (tag k interior : Nat) :=
    tag + (a <<< 4) + (interior <<< 8) + (b <<< (4*(k+2)))
  if j < 2 then pack (7+j) 0 0 else
    let t := j-2
    let twoCount := 2 * W40Ordinal.chooseSmall gap 2
    if t < twoCount then
      pack (4+t%2) 2 (combination gap (a+1) 2 (t/2))
    else if t-twoCount < gap then
      pack 3 1 (a+1+(t-twoCount))
    else pack 6 3 (combination gap (a+1) 3 (t-twoCount-gap))

def unit (a b c : Nat) (positive : Bool) : Nat :=
  9 + (a <<< 4) + (b <<< 8) + (c <<< 12) + (positive.toNat <<< 28)

/-- Row index is zero based. The two booleans are the canonical case split. -/
def ruleAt (first second : Bool) (i : Nat) : Nat :=
  if i < 14560 then
    (combination 16 0 4 (i/8) <<< 4) + (((i%8)/2 + 4*(i%2)) <<< 28)
  else if i < 18928 then 1 + (combination 16 0 5 (i-14560) <<< 4)
  else if i < 26936 then 2 + (combination 16 0 6 (i-18928) <<< 4)
  else if i < 35744 then pairRule (i-26936)
  else match i-35744 with
    | 0 => unit 6 7 8 false
    | 1 => unit 7 8 9 false
    | 2 => unit 5 6 7 true
    | 3 => unit 8 9 10 true
    | 4 => unit 12 13 14 first
    | 5 => if first then unit 10 11 12 second else unit 6 9 11 second
    | _ => 0

end W40FastOrdinal
