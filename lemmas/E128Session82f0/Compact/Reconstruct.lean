import E128Session82f0.Compact.Certificate
import E128Session82f0.Compact.ReconstructArithmetic

/-
Session sess-20261211-2255-82f0. Pure integer data reconstruction for compact
certificates. These computations do not prove a real inequality. Their output
must pass the independent CheckLeaf proposition before leaf_sound applies.
Failure returns denominator zero, which CheckLeaf rejects.
This source is an uncompiled draft pending the strict hosted gate.
-/

set_option autoImplicit false

namespace E128Session82f0.Compact

/-- Variables are ordered as products, squares, then halves, matching the
exact rational reconstruction records. The geometry's input weights are ignored. -/
def basisColumn {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r)
    (k : ℕ) (i j : V) : ℤ :=
  if hp : k < d.productCount then
    let p := d.products ⟨k, hp⟩
    25 * symProd (facet s p.left) (facet s p.right) i j
  else if hs : k < d.productCount + d.squareCount then
    let q := d.squares ⟨k - d.productCount, by omega⟩
    40000 * symProd q.normal q.normal i j
  else if hh : k < d.productCount + d.squareCount + d.halfCount then
    let h := d.halves ⟨k - d.productCount - d.squareCount, by omega⟩
    40000 * energy2 g h.half i j
  else 0

/-- Upper-triangle bits are ordered (0,0),(0,1),...,(12,12). Each selected
coefficient is constrained to zero residual; half-mixture mass is always one. -/
def basisMatrix {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r)
    (zeroMask : ℕ) : IntegerMatrix := Id.run do
  let count := d.productCount + d.squareCount + d.halfCount
  let mut rows : IntegerMatrix := #[]
  let mut bit := 0
  for i in List.finRange 13 do
    for j in List.finRange 13 do
      if i.val ≤ j.val then
        if zeroMask.testBit bit then
          let row := ((List.range count).map (fun k => basisColumn s g d k i j) ++ [3200]).toArray
          let common := row.foldl (fun q value => Nat.gcd q value.natAbs) 0
          rows := rows.push (if common = 0 then row else row.map fun value => value / (common : ℤ))
        bit := bit + 1
  let mixture := ((List.range count).map
    (fun k => if d.productCount + d.squareCount ≤ k then (1 : ℤ) else 0) ++ [1]).toArray
  return rows.push mixture

def reweightLeaf {r : ℕ} (d : Leaf r) (den : ℕ) (weights : Array ℕ) : Leaf r where
  den := den
  productCount := d.productCount
  products t :=
    { left := (d.products t).left
      right := (d.products t).right
      weight := weights[t.val]?.getD 0 }
  squareCount := d.squareCount
  squares t :=
    { normal := (d.squares t).normal
      weight := weights[d.productCount + t.val]?.getD 0 }
  halfCount := d.halfCount
  halves t :=
    { half := (d.halves t).half
      low := (d.halves t).low
      high := (d.halves t).high
      weight := weights[d.productCount + d.squareCount + t.val]?.getD 0 }

def reconstructedLeaf {r : ℕ} (s : LinearSystem r) (g : Graph)
    (template : Leaf r) (zeroMask : ℕ) : Leaf r :=
  let count := template.productCount + template.squareCount + template.halfCount
  match solveIntegerWeights count (basisMatrix s g template zeroMask) with
  | none => reweightLeaf template 0 #[]
  | some (den, weights) => reweightLeaf template den weights

end E128Session82f0.Compact
