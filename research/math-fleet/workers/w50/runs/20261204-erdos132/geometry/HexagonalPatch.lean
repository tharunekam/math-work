import Mathlib

namespace Erdos132.HexagonalPatch

abbrev Site := ℤ × ℤ

def patch : List Site := [(-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)]

def norm (p : Site) : ℤ := p.1^2+p.1*p.2+p.2^2

def separation (p q : Site) : ℤ := norm (p.1-q.1,p.2-q.2)

def edgeSquares : List Site → List ℤ
  | [] => []
  | p::tail => tail.map (separation p) ++ edgeSquares tail

def labels : List ℤ := [1,3,4,7,9,12,13,16]

def occurrences (points : List Site) : List ℕ :=
  labels.map (fun r => ((edgeSquares points).filter (fun d => d == r)).length)

def pinCap (a b c : Site) : Bool := Id.run do
  let x := b.1-a.1
  let y := b.2-a.2
  let u := c.1-a.1
  let v := c.2-a.2
  let d := x*v-y*u
  if d == 0 then return true
  let p := norm b-norm a
  let q := norm c-norm a
  let l := p*v-q*y
  let m := x*q-u*p
  let side := fun t : Site => d*norm t-l*t.1-m*t.2
  return decide ((patch.filter (fun t => side t == side a)).length ≤ 6)

def checkPairs (p : Site) : List Site → Bool
  | [] => true
  | q::tail => tail.all (pinCap p q) && checkPairs p tail

def checkTriples : List Site → Bool
  | [] => true
  | p::tail => checkPairs p tail && checkTriples tail

def seventeen : List Site := (patch.drop 1).take 17

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem planar_norm (x y s : ℝ) (hs : s^2=3) :
    (x+y/2)^2+(s*y/2)^2=x^2+x*y+y^2 := by
  linear_combination (y^2/4)*hs

theorem spectra :
    patch.length=19 ∧ patch.Nodup ∧ seventeen.length=17 ∧
    occurrences patch=[42,30,27,36,12,9,12,3] ∧
    occurrences seventeen=[36,26,21,28,10,5,8,2] := by decide +kernel

theorem every_circle_triple : checkTriples patch = true := by decide +kernel

theorem six_unit_pins : (seventeen.filter (fun p => norm p == 1)).length=6 := by decide +kernel

#print axioms planar_norm
#print axioms spectra
#print axioms every_circle_triple
#print axioms six_unit_pins
end Erdos132.HexagonalPatch
