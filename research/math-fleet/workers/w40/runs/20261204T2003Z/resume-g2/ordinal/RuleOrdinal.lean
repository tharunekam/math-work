import Init

namespace W40Ordinal

/-- All calls have n ≤ 15 and k ≤ 5. -/
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => n
  | 2 => n * (n-1) / 2
  | 3 => n * (n-1) * (n-2) / 6
  | 4 => n * (n-1) * (n-2) * (n-3) / 24
  | 5 => n * (n-1) * (n-2) * (n-3) * (n-4) / 120
  | _ => 0

/-- Unrank a lexicographically ordered k-subset of a consecutive interval.
The first point occupies the least significant nibble. Each recursive call
discards the first point of the interval, so there are at most 16 calls. -/
def combination : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _+1, _, 0, _ => 0
  | n+1, p, k+1, i =>
    let withPoint := chooseSmall n k
    if i < withPoint then
      p + (combination n (p+1) k i <<< 4)
    else combination n (p+1) (k+1) (i-withPoint)

/-- For g interior points, a pair contributes 2+2*C(g,2)+g+C(g,3) rows.
The two tables hold cumulative counts by gap, then by left endpoint. -/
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
    let twoCount := 2 * chooseSmall gap 2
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

end W40Ordinal
