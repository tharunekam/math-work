import W251Six

/-! # Integer flag scores for the restricted tetrahedron problem

Coordinates are the one-vertex extensions shown in Figures 3 and 4 of
Razborov (2010). The six link bits follow the pairs 12, 13, 14, 23, 24, 34.
The local score is 72 times the left side of (8) minus its right side. -/

namespace W251Flags

structure First where
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ

structure Second where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ
  g3 : ℤ
  g4 : ℤ
  g5 : ℤ

def first : ℕ → First
  | 33 | 18 | 12 => ⟨1,1,0,0⟩
  | 36 | 20 | 48 => ⟨-1,0,0,0⟩
  | 52 => ⟨0,2,0,0⟩
  | 11 => ⟨0,-1,0,0⟩
  | 37 | 22 | 49 | 50 | 28 | 44 => ⟨0,0,1,0⟩
  | 15 | 27 | 43 => ⟨0,0,0,1⟩
  | _ => ⟨0,0,0,0⟩

def second : ℕ → Second
  | 32 => ⟨0,1,1,0,0,0⟩
  | 33 => ⟨0,-1,0,0,0,0⟩
  | 31 => ⟨0,0,-1,0,0,0⟩
  | 36 | 40 => ⟨-1,0,0,1,0,0⟩
  | 34 | 48 => ⟨1,0,0,1,0,0⟩
  | 18 => ⟨2,0,0,0,1,0⟩
  | 12 => ⟨-2,0,0,0,1,0⟩
  | 50 => ⟨2,0,0,0,0,0⟩
  | 44 => ⟨-2,0,0,0,0,0⟩
  | 11 | 21 => ⟨0,0,0,0,0,1⟩
  | _ => ⟨0,0,0,0,0,0⟩

/-- The bilinear forms have integer coefficients; the paper divides them by 24. -/
def firstCross (x y : First) : ℤ :=
  x.x1*(32*y.x1-4*y.x2-22*y.x3+25*y.x4) +
  x.x2*(-4*y.x1+16*y.x2+y.x3-13*y.x4) +
  x.x3*(-22*y.x1+y.x2+17*y.x3-17*y.x4) +
  x.x4*(25*y.x1-13*y.x2-17*y.x3+27*y.x4)

def secondCross (x y : Second) : ℤ :=
  x.g1*(64*y.g1-20*y.g2+6*y.g3-42*y.g4+44*y.g5) +
  x.g2*(-20*y.g1+40*y.g2+25*y.g3-41*y.g4-19*y.g5) +
  x.g3*(6*y.g1+25*y.g2+28*y.g3-55*y.g4-y.g5) +
  x.g4*(-42*y.g1-41*y.g2-55*y.g3+131*y.g4-18*y.g5) +
  x.g5*(44*y.g1-19*y.g2-y.g3-18*y.g4+33*y.g5)

def rootType (e : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  e 0 1 2 + 2*e 0 1 3 + 4*e 0 2 3 + 8*e 1 2 3

def extension (e : ℕ → ℕ → ℕ → ℕ) (v : ℕ) : ℕ :=
  e 0 1 v + 2*e 0 2 v + 4*e 0 3 v + 8*e 1 2 v + 16*e 1 3 v + 32*e 2 3 v

def correction (root x y : ℕ) : ℤ :=
  match root with
  | 1 => 3 * firstCross (first x) (first y)
  | 3 => 36 * (second x).g0 * (second y).g0 + 3 * secondCross (second x) (second y)
  | _ => 0

/-- One ordered sample, as an integer with common denominator 72. -/
def scoreOf (e : ℕ → ℕ → ℕ → ℕ) : ℤ :=
  8*(9*(e 0 1 2 : ℤ)-4)*(1-(e 0 3 4 : ℤ)) -
    correction (rootType e) (extension e 4) (extension e 5)

def slotEdge (m : ℕ) (p : List ℕ) (a b c : ℕ) : ℕ :=
  W251Six.edge m p[a]! p[b]! p[c]!

def slotScore (m : ℕ) (p : List ℕ) : ℤ := scoreOf (slotEdge m p)

/-- 720 times the mean integer score over all labelings of six vertices. -/
def totalScore (m : ℕ) : ℤ :=
  ((List.range 6).permutations.map (slotScore m)).sum

end W251Flags
