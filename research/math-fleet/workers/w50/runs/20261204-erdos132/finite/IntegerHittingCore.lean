import Init

namespace Erdos132.IntegerHitting

/-- Integer arithmetic circuits recovered from a published signed identity. -/
inductive Expr where
  | lit : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

namespace Expr

def width : Expr → Nat
  | .lit _ => 0
  | .var i => i+1
  | .add f g | .sub f g | .mul f g => max f.width g.width

def degree : Expr → Nat
  | .lit _ => 0
  | .var _ => 1
  | .add f g | .sub f g => max f.degree g.degree
  | .mul f g => f.degree+g.degree

def integer (x : Nat → Int) : Expr → Int
  | .lit c => c
  | .var i => x i
  | .add f g => f.integer x + g.integer x
  | .sub f g => f.integer x - g.integer x
  | .mul f g => f.integer x * g.integer x

/-- Triangle-inequality upper bound on the absolute value. -/
def majorant (x : Nat → Nat) : Expr → Nat
  | .lit c => c.natAbs
  | .var i => x i
  | .add f g | .sub f g => f.majorant x + g.majorant x
  | .mul f g => f.majorant x * g.majorant x

def boundsAt (s : List Nat) (j : Nat) (d : Nat) (i : Nat) : Nat :=
  if i<j then s.getD i 0 else d

/-- Each slot exceeds every possible value after replacing this and all later
slots by small grid coordinates, by more than the width of the grid. -/
def separated (f : Expr) (s : List Nat) : Bool :=
  decide (f.width ≤ s.length) && (List.range s.length).all (fun j =>
    decide (f.degree + f.majorant (boundsAt s j f.degree) < s.getD j 0))

def test (f : Expr) (s : List Nat) : Bool :=
  f.separated s && (f.integer (fun i => (s.getD i 0 : Int)) == 0)

/-- Construct a sufficient slot for every variable from its prefix. -/
def slots (f : Expr) : List Nat :=
  (List.range f.width).foldl (fun prior j =>
    prior ++ [f.degree + f.majorant (boundsAt prior j f.degree) + 1]) []

def checked (f : Expr) : Bool := f.test f.slots

end Expr
end Erdos132.IntegerHitting
