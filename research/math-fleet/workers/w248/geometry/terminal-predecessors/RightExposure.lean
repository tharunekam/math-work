import Std

namespace MO515077.RightExposure

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def neg (x : Mat) : Mat := ⟨-x.a,-x.b,-x.c,-x.d⟩

def canon (x : Mat) : Mat :=
  if x.a < 0 ∨ (x.a = 0 ∧ x.b < 0) ∨ (x.a = 0 ∧ x.b = 0 ∧ x.c < 0) ∨
      (x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d < 0) then neg x else x

def determinant (x : Mat) : Int := x.a*x.d-x.b*x.c

def neighbors (x : Mat) : List Mat :=
  [canon ⟨x.b,-x.a,x.d,-x.c⟩, canon ⟨x.a,x.a+x.b,x.c,x.c+x.d⟩,
   canon ⟨x.a,x.b-x.a,x.c,x.d-x.c⟩]

def top : List Mat :=
  [⟨1,0,-1,1⟩,
  ⟨1,-1,-1,2⟩,
  ⟨1,1,-2,-1⟩,
  ⟨1,0,-2,1⟩,
  ⟨0,1,-1,-2⟩,
  ⟨1,1,-1,0⟩,
  ⟨1,-2,0,1⟩,
  ⟨2,1,-1,0⟩,
  ⟨3,-2,-1,1⟩,
  ⟨3,1,-1,0⟩,
  ⟨1,-3,0,1⟩,
  ⟨2,-1,-1,1⟩,
  ⟨1,2,-1,-1⟩]

def exterior : List Mat :=
  [⟨0,1,-1,-1⟩,
  ⟨1,-2,-1,3⟩,
  ⟨1,2,-2,-3⟩,
  ⟨1,-1,-2,3⟩,
  ⟨0,1,-1,-3⟩,
  ⟨1,-1,0,1⟩,
  ⟨2,3,-1,-1⟩,
  ⟨3,-5,-1,2⟩,
  ⟨3,4,-1,-1⟩,
  ⟨1,-4,0,1⟩,
  ⟨2,-3,-1,2⟩,
  ⟨1,3,-1,-2⟩]

set_option maxRecDepth 100000 in
theorem top_and_exterior_counts :
    top.length = 13 ∧ exterior.length = 12 ∧ top.Nodup ∧ exterior.Nodup := by decide

set_option maxRecDepth 100000 in
theorem special_linear :
    (∀ x ∈ top, determinant x = 1 ∧ canon x = x) ∧
    (∀ x ∈ exterior, determinant x = 1 ∧ canon x = x) := by decide

set_option maxRecDepth 100000 in
theorem all_neighbors_covered :
    ∀ x ∈ top, ∀ y ∈ neighbors x, y ∈ top ∨ y ∈ exterior := by decide

set_option maxRecDepth 100000 in
theorem exterior_witnesses :
    ∀ y ∈ exterior, y ∉ top ∧ ∃ x ∈ top, y ∈ neighbors x := by decide

theorem exact_exterior (y : Mat) :
    y ∈ exterior ↔ y ∉ top ∧ ∃ x ∈ top, y ∈ neighbors x := by
  constructor
  · exact exterior_witnesses y
  · rintro ⟨hy,x,hx,hxy⟩
    exact (all_neighbors_covered x hx y hxy).resolve_left hy

#print axioms top_and_exterior_counts
#print axioms special_linear
#print axioms all_neighbors_covered
#print axioms exterior_witnesses
#print axioms exact_exterior
end MO515077.RightExposure
