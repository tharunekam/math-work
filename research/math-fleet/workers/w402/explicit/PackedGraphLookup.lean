import ExplicitGraphCore

namespace Erdos64BoundedCycles

private def matrixRow (matrix u : ℕ) : ℕ :=
  (matrix >>> (22*u)) &&& 2097151

/-- Remove the lowest occupied bit from every adjacency row. A guard bit in
each lane keeps subtraction from borrowing across a row boundary. -/
private def dropRowBits (matrix : ℕ) : ℕ :=
  matrix &&& ((matrix ||| 0x20000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000) - 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001)

private def nonemptyRows (matrix : ℕ) : ℕ :=
  W402.BitParallelReach.step matrix 2097151

structure PackedRowFields where
  order : ℕ
  edgeMask : ℕ
  pivot : ℕ
  seen : List ℕ
  seenMask : ℕ
  residual : ℕ
  matrix : ℕ

/-- Decode the original finite graph without constructing an array of lists. -/
def packedRowFields (bound basis bits : ℕ) : PackedRowFields :=
  let gap := leadingZeroBits 22 bits
  let n := bound-gap
  let (changes,tail) := variableField (bits >>> (gap+1))
  let width := n*(n-1)/2
  let graph := (basis &&& ((1 <<< width)-1)) ^^^ explicitChanges changes tail
  let matrix := W402.BitTriangle.adjacency graph n
  let once := dropRowBits matrix
  let finished := (nonemptyRows once &&& 3) ||| (nonemptyRows (dropRowBits once) &&& 2097148)
  let vertexMask := (1 <<< n)-1
  let eligible := W402.BitTriangle.vertices 21 (vertexMask &&& (2097151 ^^^ finished))
  let data := tail >>> (8*changes)
  let pivotWidth := widthFor eligible.length
  let pivot := eligible[data &&& ((1 <<< pivotWidth)-1)]?.getD 0
  let rest := data >>> pivotWidth
  let known := matrixRow matrix pivot
  let slots := if pivot < 2 then 0 else 2-(W402.BitTriangle.vertices 21 known).length
  let seen := vertexMask &&& (List.range slots).foldl
    (fun mask k => mask ||| (1 <<< ((rest >>> (5*k)) &&& 31))) known
  ⟨n,graph,pivot,W402.BitTriangle.vertices 21 seen,seen,rest >>> (5*slots),matrix⟩

private def matrixSquare (matrix u v : ℕ) : Option (Outcome × LocalWitness) :=
  let left := matrixRow matrix u &&& (2097151 ^^^ (1 <<< v))
  let right := matrixRow matrix v &&& (2097151 ^^^ (1 <<< u))
  (W402.BitTriangle.vertices 21 left).findSome? fun a =>
    let shared := right &&& matrixRow matrix a
    if shared = 0 then none else
      let b := (shared - (shared &&& (shared-1))).log2
      some (.ring u v [u,a,b,v],.ordinary .none)

private def packedForced (matrix u v : ℕ) : Option (Outcome × LocalWitness) :=
  let left := W402.BitTriangle.vertices 4 (matrixRow matrix u ||| (1 <<< v))
  let right := W402.BitTriangle.vertices 4 (matrixRow matrix v ||| (1 <<< u))
  saturatedMark u left <|> saturatedMark v right <|>
    saturatedNeighbor u left <|> saturatedNeighbor v right <|> matrixSquare matrix u v

private def packedResidual (automatic : Bool) (idx pivot neighbor n matrix : ℕ)
    (layers : W402.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
  let neighbors := fun u => W402.BitTriangle.vertices 21 (matrixRow matrix u)
  let short := fun _ : Unit => reversedClosingPath layers pivot neighbor 6
  let long := fun _ : Unit => reversedClosingPath layers pivot neighbor 14
  if automatic then
    let residual := fun _ : Unit =>
      if bits%2 = 0 then neighborResidual idx pivot neighbor neighbors (5+8*(bits/2))
      else if bits%4 = 1 then neighborResidual idx pivot neighbor neighbors (1+8*(bits/4))
      else neighborResidual idx pivot neighbor neighbors (7+8*(bits/4))
    if matrixRow matrix neighbor = 0 ∨ n < 8 then residual () else
      match short () with
      | some path => ((.ring pivot neighbor path,.ordinary .none),bits)
      | none =>
        if n < 16 then residual () else
          match long () with
          | some path => ((.ring pivot neighbor path,.ordinary .none),bits)
          | none => residual ()
  else
    if bits%2 = 0 then ((.ring pivot neighbor ((short ()).getD []),.ordinary .none),bits/2)
    else if bits%8 = 3 then ((.ring pivot neighbor ((long ()).getD []),.ordinary .none),bits/8)
    else neighborResidual idx pivot neighbor neighbors bits

private def packedEntries (pivot matrix seen : ℕ)
    (residual : ℕ → ℕ → (Outcome × LocalWitness) × ℕ) : ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0,_,_ => []
  | count+1,j,bits =>
    if j = pivot ∨ seen.testBit j = true then
      (.previous 0,.ordinary .none)::packedEntries pivot matrix seen residual count (j+1) bits
    else match packedForced matrix pivot j with
      | some action => action::packedEntries pivot matrix seen residual count (j+1) bits
      | none =>
        let (action,rest) := residual j bits
        action::packedEntries pivot matrix seen residual count (j+1) rest

/-- This is an untrusted source of finite witnesses. The original
paired-row theorem checks every action against the decoded graph. -/
def packedGraphActions (automatic : Bool) (idx : ℕ) (r : PackedRowFields) (count : ℕ) :
    List (Outcome × LocalWitness) :=
  let layers := W402.BitTriangle.cache r.matrix r.pivot (if r.order < 16 then 6 else 14)
  packedEntries r.pivot r.matrix r.seenMask
    (fun j => packedResidual automatic idx r.pivot j r.order r.matrix layers) count 0 r.residual

end Erdos64BoundedCycles
