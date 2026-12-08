import Init.Data.Rat
import Init.Data.Nat.Sqrt.Basic

namespace Erdos132.ShellFrequencyTable
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def squareRoot (q : Rat) : Rat :=
  if q.num<0 then 0 else mkRat (Int.ofNat q.num.natAbs.sqrt) q.den.sqrt

abbrev Row := Rat × Rat

/-- H is the fixed product of the normalized squared radii; s is the sum offset. -/
def decagonal : List Row :=
  [(4,-1),(4,1),(20,-5),(20,5),(5/4,0)]

def twentyFour : List Row :=
  [(3,0),(3/2,0),(1,0),(3/4,0),(2,-1),(2,1),(6,-3),(6,3)]

def overlapSlopes (rows : List Row) : List Rat := ((rows.flatMap fun p => rows.flatMap fun q =>
  let x := (p.1-q.1)/(p.2-q.2)
  if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ 0<x then [x+p.1/x-p.2] else []).eraseDups)

/-- Only the larger of two positive rational roots is needed. -/
def ratioFor (row : Row) (f : Rat) : List Rat :=
  let s := f+row.2
  let delta := s*s-4*row.1
  let r := squareRoot delta
  if 0<s ∧ r*r=delta then [(((s+r)/2)*((s+r)/2))/row.1] else []

def ratios (row : Row) (fs : List Rat) : List Rat :=
  (fs.flatMap (ratioFor row)).eraseDups

def sameSet (a b : List Rat) : Bool := a.all b.contains && b.all a.contains

theorem decagonal_slopes :
    sameSet (overlapSlopes decagonal) [141/44,4,49/12,31/6] = true := by decide +kernel

theorem decagonal_ratios :
    sameSet ((ratios (4,-1) (overlapSlopes decagonal)) ++
      (ratios (4,1) (overlapSlopes decagonal))) [16/9,121/64,4] = true := by decide +kernel

theorem no_decagonal_triangle :
    ([16/9,121/64,4] : List Rat).all (fun x =>
      ([16/9,121/64,4] : List Rat).all (fun y => !([16/9,121/64,4] : List Rat).contains (x*y))) = true := by decide +kernel

theorem twentyfour_slopes :
    sameSet (overlapSlopes twentyFour) [37/20,2,61/28,34/15,5/2,7/2,4] = true := by decide +kernel

theorem twentyfour_ratios :
    sameSet (twentyFour.flatMap fun r => ratios r (overlapSlopes twentyFour))
      [4/3,3,3/2,6,1,25/9,4,25/12,49/12,2,32/25,8,96/49,54/25,8/3] = true := by decide +kernel

#print axioms decagonal_slopes
#print axioms decagonal_ratios
#print axioms no_decagonal_triangle
#print axioms twentyfour_slopes
#print axioms twentyfour_ratios
end Erdos132.ShellFrequencyTable
