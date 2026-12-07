import Init

namespace Erdos132.SevenResiduePhase

def partialRepresentatives : Array (Array Nat) := #[#[0,1,2,3,4,5,6],
  #[0,1,2,3,4,6,5],
  #[0,1,2,3,5,6,4],
  #[0,1,2,4,3,6,5],
  #[0,1,2,4,6,5,3],
  #[0,1,2,5,6,3,4],
  #[0,1,2,5,6,4,3]]

def floorMatrix : Array (Array Nat) := #[
  #[0,0,0,0,0], #[0,1,1,2,2], #[0,1,2,3,3], #[0,2,3,4,4], #[0,2,3,4,5]]

def inverses : Array Nat := #[0,1,4,5,2,3,6]

structure Edge where
  first : Nat
  last : Nat
  product : Nat
  slope : Nat
  deriving Inhabited

def edges (perm : Array Nat) : List Edge :=
  (List.range 7).flatMap fun i =>
    ((List.range 7).filter fun j => i < j).map fun j =>
      let x := j-i
      let y := (perm[j]! + 7 - perm[i]!) % 7
      ⟨i,j,(x*y)%7,(y*inverses[x]!)%7⟩

def sizeRow (code : Nat) : Array Nat :=
  ((List.range 7).map fun i => (code / 5^i) % 5).toArray

def hits (e : Edge) (sizes : Array Nat) : Nat :=
  floorMatrix[sizes[e.first]!]![sizes[e.last]!]!

def checkOne (es : List Edge) (sizes : Array Nat) : Bool := Id.run do
  let n := sizes.toList.sum
  let pairs := es.foldl (fun cnt e => cnt + sizes[e.first]! * sizes[e.last]!) 0
  if pairs ≤ n then return true
  let k := (pairs-1)/n
  let labels := es.foldl (fun tab e =>
      tab.set! e.product (max tab[e.product]! (hits e sizes))) (Array.replicate 7 0)
  let lower := labels.toList.sum
  if k < lower then return true
  if k != lower then return false
  for i in List.range 7 do
    if 2 ≤ sizes[i]! then
      let neighbors := es.filter fun e =>
        labels[e.product]! == 1 &&
        ((e.first == i && sizes[e.last]! != 0) || (e.last == i && sizes[e.first]! != 0))
      if neighbors.any (fun e => neighbors.any fun f => e.slope != f.slope) then
        return true
      if k+2 ≤ neighbors.length then return true
  return false

def page (r start count : Nat) : Bool :=
  let es := edges partialRepresentatives[r]!
  (List.range count).all fun i => checkOne es (sizeRow (start+i))

-- A failed check is not masked by an upper bound on the row in this definition.
-- The producer partitions [0,5^7) without overlap for each of the seven representatives.
theorem smoke_square : page 5 0 1 = true := by decide +kernel

#print axioms smoke_square
end Erdos132.SevenResiduePhase
