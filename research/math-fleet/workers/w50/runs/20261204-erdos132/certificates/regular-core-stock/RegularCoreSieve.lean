import Mathlib

/-! Independent finite arithmetic sieve for the three polygonal fourteen-site cores.
The congruence check uses numerators after clearing the nonzero anchor denominator. -/
namespace Erdos132.RegularCoreSieve

abbrev Coeff := List ℤ
structure Entry where
  residue : ℕ
  coeff : Coeff
  deriving Repr, Inhabited, DecidableEq
structure Data where
  order : ℕ
  prime : ℕ
  root : ℕ
  polynomial : Coeff
  center : Bool
  missing : Option ℕ
  cosines : Array Entry
  palette : List Entry
  deriving Repr

def addMod (d : Data) (x y : ℕ) := (x+y)%d.prime

def subMod (d : Data) (x y : ℕ) := (x+d.prime-y)%d.prime

def mulMod (d : Data) (x y : ℕ) := (x*y)%d.prime

def subtract (a b : Coeff) : Coeff := List.zipWith (· - ·) a b

def phase (d : Data) (a j : ℕ) : ℕ := (a+2*d.order-2*j)%(2*d.order)

def mirror (d : Data) (s : ℕ) : ℕ := min s (2*d.order-s)

def cosAt (d : Data) (i : ℕ) : Entry := d.cosines[i]!

def sites (d : Data) : List ℕ :=
  (List.range d.order).filter (fun j => decide (d.missing ≠ some j))

def bins (d : Data) (axis : ℕ) : List ℕ :=
  ((sites d).map (fun j => mirror d (phase d axis j))).eraseDups

def xMul (poly coeff : Coeff) : Coeff :=
  let lead := coeff.getLastD 0
  List.zipWith (fun a b => a-lead*b) ((0 :: coeff).take coeff.length) (poly.take coeff.length)

def dataOK (d : Data) : Bool :=
  let dim := d.polynomial.length-1
  let order := 2*d.order
  let residues := (List.range order).map (fun i => d.root^i % d.prime)
  let eOne : Coeff := 1 :: List.replicate (dim-1) 0
  let eTwo : Coeff := 2 :: List.replicate (dim-1) 0
  let eT : Coeff := 0 :: 1 :: List.replicate (dim-2) 0
  let chord := fun (j : ℕ) =>
    let c := cosAt d (2*(j+1))
    (⟨subMod d 2 c.residue, subtract eTwo c.coeff⟩ : Entry)
  let old := (List.range (d.order/2)).map chord ++ (if d.center then [⟨1,eOne⟩] else [])
  decide (d.polynomial.getLastD 0=1) && decide (d.cosines.size=d.order+1) &&
    decide (d.root^order % d.prime=1) && decide (residues.eraseDups.length=order) &&
    decide ((cosAt d 0).coeff=eTwo) && decide ((cosAt d 1).coeff=eT) &&
    ((List.range (d.order+1)).all fun i =>
      decide ((cosAt d i).residue=(d.root^i % d.prime + d.root^(order-i) % d.prime)%d.prime)) &&
    ((List.range (d.order-1)).all fun i => decide ((cosAt d (i+2)).coeff =
      subtract (xMul d.polynomial (cosAt d (i+1)).coeff) (cosAt d i).coeff)) &&
    decide (d.palette=old)

/-- True when the specialization excludes the tuple, or its characteristic-zero
coefficients certify a signed unit and a vertex phase. -/
def passes (d : Data) (axis i j : ℕ) (a b : Entry) : Bool := Id.run do
  if a.residue = b.residue then return true
  let ci := cosAt d i
  let cj := cosAt d j
  let x := subMod d a.residue b.residue
  let y := subMod d cj.residue ci.residue
  if y = 0 then return false
  let yy := mulMod d y y
  let xx := mulMod d x x
  let xy := mulMod d x y
  let spoke := fun k => subMod d (addMod d xx yy) (mulMod d xy (cosAt d k).residue)
  if spoke i ≠ mulMod d a.residue yy then return true
  let sum := (d.palette.map (fun c => mulMod d c.residue yy)) ++
    ((bins d axis).map spoke) ++ (if d.center then [xx] else [])
  if 11 < ((sum.filter (fun k => decide (k ≠ 0))).eraseDups).length then return true
  let exactX := subtract a.coeff b.coeff
  let exactY := subtract cj.coeff ci.coeff
  return (decide (exactX = exactY) && decide (axis%2=0)) ||
    (decide (exactX = exactY.map (fun u => -u)) && decide ((axis+d.order)%2=0))

def axisOK (d : Data) (a : ℕ) : Bool :=
  let B := bins d a
  B.all fun i => B.all fun j => decide (j≤i) ||
    (d.palette.all fun u => d.palette.all fun v => passes d a i j u v)

end Erdos132.RegularCoreSieve
