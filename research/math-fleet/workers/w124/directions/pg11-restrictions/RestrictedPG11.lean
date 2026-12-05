import Std

/-! Two explicit ten-point induced restrictions in PG(2,11). The coordinates
are projectively normalized. The determinant is tested by comparing its
positive and negative monomial sums modulo eleven. -/
namespace MO460505.RestrictedPG11

abbrev Point := Nat × Nat × Nat
abbrev Triple := Nat × Nat × Nat

def normalized (p : Point) : Bool :=
  let (a,b,c) := p
  a < 11 && b < 11 && c < 11 &&
    (a == 1 || (a == 0 && b == 1) || (a == 0 && b == 0 && c == 1))

def collinear (p q r : Point) : Bool :=
  let (a,b,c) := p
  let (d,e,f) := q
  let (g,h,i) := r
  (a*e*i + b*f*g + c*d*h) % 11 == (a*f*h + b*d*i + c*e*g) % 11

def realizes (coordinates : List (Nat × Point)) (blocks : List Triple) : Bool :=
  coordinates.length == 10 &&
  coordinates.all (fun v => normalized v.2) &&
  (coordinates.map Prod.fst).eraseDups.length == 10 &&
  (coordinates.map Prod.snd).eraseDups.length == 10 &&
  coordinates.all (fun x => coordinates.all (fun y => coordinates.all (fun z =>
    !(x.1 < y.1 && y.1 < z.1) ||
      (collinear x.2 y.2 z.2 == blocks.contains (x.1,y.1,z.1)))))

def coordinates0 : List (Nat × Point) := [(3, (1, 0, 0)), (4, (0, 1, 0)), (5, (0, 0, 1)), (6, (1, 1, 1)), (7, (1, 3, 8)), (8, (1, 2, 5)), (9, (1, 10, 5)), (10, (1, 3, 2)), (11, (1, 2, 2)), (12, (1, 10, 1))]

def design0 : List Triple := [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (0, 9, 10), (0, 11, 12), (1, 3, 5), (1, 4, 7), (1, 6, 8), (1, 9, 11), (1, 10, 12), (2, 3, 9), (2, 4, 5), (2, 6, 10), (2, 7, 11), (2, 8, 12), (3, 6, 11), (3, 7, 12), (3, 8, 10), (4, 6, 12), (4, 8, 9), (4, 10, 11), (5, 7, 10), (5, 8, 11), (5, 9, 12), (6, 7, 9)]

theorem design0_ten : realizes coordinates0 design0 = true := by decide +kernel
#print axioms design0_ten

def coordinates1 : List (Nat × Point) := [(3, (1, 0, 0)), (4, (0, 1, 0)), (5, (0, 0, 1)), (6, (1, 1, 1)), (7, (1, 2, 6)), (8, (1, 8, 9)), (9, (1, 7, 9)), (10, (1, 8, 2)), (11, (1, 2, 2)), (12, (1, 7, 1))]

def design1 : List Triple := [(0, 1, 2), (0, 3, 4), (0, 5, 6), (0, 7, 8), (0, 9, 10), (0, 11, 12), (1, 3, 5), (1, 4, 7), (1, 6, 8), (1, 9, 11), (1, 10, 12), (2, 3, 9), (2, 4, 5), (2, 6, 10), (2, 7, 12), (2, 8, 11), (3, 6, 11), (3, 7, 10), (3, 8, 12), (4, 6, 12), (4, 8, 9), (4, 10, 11), (5, 7, 11), (5, 8, 10), (5, 9, 12), (6, 7, 9)]

theorem design1_ten : realizes coordinates1 design1 = true := by decide +kernel
#print axioms design1_ten

end MO460505.RestrictedPG11
