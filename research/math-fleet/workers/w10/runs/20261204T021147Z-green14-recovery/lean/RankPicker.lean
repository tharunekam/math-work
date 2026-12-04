import RankData

namespace Green14Rank

structure RankState where
  chunks : List Nat
  low : Nat
  avail : Nat
  position : Nat

def initial : RankState := ⟨rankWords, 0, 0, 0⟩

def nextBit (s : RankState) : Option (Nat × RankState) :=
  if 831407 ≤ s.position then none else
  match s.avail with
  | 0 => match s.chunks with
    | [] => none
    | w :: ws => some (w % 2, ⟨ws, w >>> 1, 255, s.position + 1⟩)
  | n + 1 => some (s.low % 2, ⟨s.chunks, s.low >>> 1, n, s.position + 1⟩)

def readBits : Nat → Nat → RankState → Option (Nat × RankState)
  | 0, acc, s => some (acc, s)
  | n + 1, acc, s => do
    let (bit, rest) ← nextBit s
    readBits n (2 * acc + bit) rest

def readRank (k : Nat) (s : RankState) : Option (Nat × RankState) := do
  let width := if k ≤ 2 then 1 else if k ≤ 4 then 2 else if k ≤ 8 then 3 else 4
  let cutoff := 2 ^ width - k
  let (prefix, rest) ← readBits (width - 1) 0 s
  if prefix < cutoff then return (prefix, rest)
  let (bit, next) ← nextBit rest
  return (2 * prefix + bit - cutoff, next)

def dropLowest (mask : Nat) : Nat := mask &&& (mask - 1)

def smallCount : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, mask, acc =>
      if mask = 0 then acc else smallCount n (dropLowest mask) (acc + 1)

def shortest (red blue : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], size, saved => (size, saved)
  | mask :: tail, size, saved =>
    if red &&& mask = 0 then
      let free := mask ^^^ (mask &&& blue)
      let count := smallCount size free 0
      if count ≤ 2 then (count, free)
      else if count < size then shortest red blue tail count free
      else shortest red blue tail size saved
    else shortest red blue tail size saved

def selectBit : Nat → Nat → Nat
  | 0, mask => (mask ^^^ dropLowest mask).log2
  | rank + 1, mask => selectBit rank (dropLowest mask)

def pick (s : RankState) (red blue : Nat) : Option (Nat × RankState) := do
  let (k, candidates) := shortest red blue positiveMasks 16 0
  if k < 2 ∨ 15 < k then none else
    let (rank, rest) ← readRank k s
    return (selectBit rank candidates, rest)

end Green14Rank
