import Std
namespace FleetHelpers.NineColourRigid

/-- The directed edges of the twin-free uniform nine-colour extremizer.
In a row, the most significant used bit is column zero. -/
def row : Nat → Nat
  | 0 => 7
  | 1 => 11
  | 2 => 25
  | 3 => 448
  | 4 => 388
  | 5 => 262
  | 6 => 224
  | 7 => 112
  | 8 => 56
  | _ => 0

def arc (i j : Nat) : Bool := (row i).testBit (8-j)
def goodAt (i j k : Nat) : Bool :=
  !(arc i j && arc i k) && (arc i j || arc j i || arc i k || arc k i)
def edge (i j k : Nat) : Bool := goodAt i j k && goodAt j k i && goodAt k i j

def labels := List.range 9
def safeAt (i : Nat) : Bool := labels.all fun j => labels.all fun k =>
  labels.all fun l => !(edge i j k && edge i j l && edge i k l && edge j k l)
def sliceCount (i : Nat) : Nat :=
  (labels.map fun j => (labels.filter (edge i j)).length).sum
def distinguish (i j : Nat) : Bool :=
  labels.any fun k => labels.any fun l => edge i k l != edge j k l
def separated : Bool := labels.all fun i => labels.all fun j => (i == j) || distinguish i j
end FleetHelpers.NineColourRigid
