import Init

/-! Small integer matrix certificates. The row definitions implement the feature
columns, and every dot product is reduced in Lean's kernel. -/

namespace IntegerSpokeMinors

def quad (x y : Int) := [1,x,y,x*x,x*y,y*y]

def cube : List (List Int) := (List.range 8).map fun i =>
  let a : Int := (i / 4 : Nat)
  let b : Int := (i / 2 % 2 : Nat)
  let c : Int := (i % 2 : Nat)
  quad (b-a) (c-a) ++ [a]

def grid : List (List Int) :=
  [quad 0 0,quad 1 0,quad 2 0,quad 0 1,quad 0 2,quad 1 1]

def productEntry (a b : List (List Int)) (i j : Nat) : Int :=
  ((List.range b.length).map fun k => (a[i]!)[k]! * (b[k]!)[j]!).sum

def scaledIdentity (a b : List (List Int)) (n : Nat) :=
  (List.range n).all fun i => (List.range n).all fun j =>
    productEntry a b i j == (if i = j then 4 else 0)

def cubeLeft : List (List Int) :=
  [[4,0,0,0,0,0,0],
   [0,-2,0,2,-2,0,2],
   [0,0,-2,2,-2,2,0],
   [-4,2,4,-2,2,0,-2],
   [4,-4,-4,4,0,0,0],
   [-4,4,2,-2,2,-2,0],
   [0,-4,-4,4,-4,4,4]]

def gridLeft : List (List Int) :=
  [[4,0,0,0,0,0],
   [-6,8,-2,0,0,0],
   [-6,0,0,8,-2,0],
   [2,-4,2,0,0,0],
   [4,-4,0,-4,0,4],
   [2,0,0,-4,2,0]]

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- A left inverse up to 4 for the first seven binary rows. -/
theorem binaryInverse : scaledIdentity cubeLeft (cube.take 7) 7 = true := by decide

/-- All eight rows satisfy a single relation with every coefficient equal to
one or negative one, so any omitted row is recovered from the other seven. -/
theorem alternatingCube : (List.range 7).all (fun j =>
    productEntry [[1,-1,-1,1,-1,1,1,-1]] cube 0 j == 0) = true := by decide

/-- A left inverse up to 4 for the six-node conic interpolation table. -/
theorem gridInverse : scaledIdentity gridLeft grid 6 = true := by decide

#print axioms binaryInverse
#print axioms alternatingCube
#print axioms gridInverse

end IntegerSpokeMinors
