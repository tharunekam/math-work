import Std

namespace Erdos132.F25ElevenLengths

/-- Axial integer coordinates for the triangular lattice. -/
def points : List (Int × Int) :=
  [(-4,2),(-3,-1),(-3,0),(-3,1),(-3,2),
   (-2,-1),(-2,0),(-2,1),(-2,2),(-2,3),
   (-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),
   (0,-3),(0,-2),(0,-1),(0,0),(0,1),
   (1,-2),(1,-1),(1,0),(1,1),(2,-2)]

def digit (p : Int × Int) := (p.1 % 5,p.2 % 5)

def squared (p q : Int × Int) : Int :=
  let x := p.1-q.1
  let y := p.2-q.2
  x*x+x*y+y*y

def unorderedSquared (L : List (Int × Int)) : List Int :=
  match L with
  | [] => []
  | p :: tail => (tail.map (squared p)) ++ unorderedSquared tail

def palette : List Int := [1,3,4,7,9,12,13,16,19,21,28]

theorem all_digits : points.length=25 ∧ (points.map digit).Nodup := by decide +kernel

theorem exact_spectrum :
    palette.length=11 ∧ palette.Nodup ∧
      (unorderedSquared points).all (fun z => palette.contains z)=true ∧
      palette.all (fun z => (unorderedSquared points).contains z)=true := by decide +kernel

end Erdos132.F25ElevenLengths
#print axioms Erdos132.F25ElevenLengths.all_digits
#print axioms Erdos132.F25ElevenLengths.exact_spectrum
