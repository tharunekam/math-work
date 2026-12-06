prelude
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.Sort.Basic
import Init.Data.List.Erase
import Init.Tactics

namespace CayleyGrowth.MarginalTrade

structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, BEq

def mul (g h : Matrix) : Matrix :=
  ⟨g.a*h.a+g.b*h.c, g.a*h.b+g.b*h.d, g.c*h.a+g.d*h.c, g.c*h.b+g.d*h.d⟩

def inv (g : Matrix) : Matrix := ⟨g.d, -g.b, -g.c, g.a⟩
def reflected (g : Matrix) : Matrix := ⟨g.a, -g.b, -g.c, g.d⟩
def negative (g : Matrix) : Matrix := ⟨-g.a, -g.b, -g.c, -g.d⟩
def S : Matrix := ⟨0,-1,1,0⟩
def T : Matrix := ⟨1,1,0,1⟩
def marks : List Matrix := [S,inv S,T,inv T]

def X : List Matrix := [
  ⟨5, 1, 4, 1⟩, ⟨-5, -1, -4, -1⟩, ⟨1, -1, -4, 5⟩, ⟨-1, 1, 4, -5⟩,
  ⟨5, -1, -4, 1⟩, ⟨-5, 1, 4, -1⟩, ⟨1, 1, 4, 5⟩, ⟨-1, -1, -4, -5⟩,
  ⟨-6, 11, -5, 9⟩, ⟨6, -11, 5, -9⟩, ⟨9, -11, 5, -6⟩, ⟨-9, 11, -5, 6⟩,
  ⟨-6, -11, 5, 9⟩, ⟨6, 11, -5, -9⟩, ⟨9, 11, -5, -6⟩, ⟨-9, -11, 5, 6⟩,
  ⟨6, 1, -1, 0⟩, ⟨-6, -1, 1, 0⟩, ⟨0, -1, 1, 6⟩, ⟨0, 1, -1, -6⟩,
  ⟨6, -1, 1, 0⟩, ⟨-6, 1, -1, 0⟩, ⟨0, 1, -1, 6⟩, ⟨0, -1, 1, -6⟩,
  ⟨-5, -11, 1, 2⟩, ⟨5, 11, -1, -2⟩, ⟨2, 11, -1, -5⟩, ⟨-2, -11, 1, 5⟩,
  ⟨-5, 11, -1, 2⟩, ⟨5, -11, 1, -2⟩, ⟨2, -11, 1, -5⟩, ⟨-2, 11, -1, 5⟩,
  ⟨-3, -1, 1, 0⟩, ⟨3, 1, -1, 0⟩, ⟨0, 1, -1, -3⟩, ⟨0, -1, 1, 3⟩,
  ⟨-3, 1, -1, 0⟩, ⟨3, -1, 1, 0⟩, ⟨0, -1, 1, -3⟩, ⟨0, 1, -1, 3⟩,
  ⟨4, -7, -1, 2⟩, ⟨-4, 7, 1, -2⟩, ⟨2, 7, 1, 4⟩, ⟨-2, -7, -1, -4⟩,
  ⟨4, 7, 1, 2⟩, ⟨-4, -7, -1, -2⟩, ⟨2, -7, -1, 4⟩, ⟨-2, 7, 1, -4⟩,
  ⟨4, 1, -5, -1⟩, ⟨-4, -1, 5, 1⟩, ⟨-1, -1, 5, 4⟩, ⟨1, 1, -5, -4⟩,
  ⟨4, -1, 5, -1⟩, ⟨-4, 1, -5, 1⟩, ⟨-1, 1, -5, 4⟩, ⟨1, -1, 5, -4⟩,
  ⟨-3, -7, 4, 9⟩, ⟨3, 7, -4, -9⟩, ⟨9, 7, -4, -3⟩, ⟨-9, -7, 4, 3⟩,
  ⟨-3, 7, -4, 9⟩, ⟨3, -7, 4, -9⟩, ⟨9, -7, 4, -3⟩, ⟨-9, 7, -4, 3⟩]

def Y : List Matrix := [
  ⟨-6, -1, -5, -1⟩, ⟨6, 1, 5, 1⟩, ⟨-1, 1, 5, -6⟩, ⟨1, -1, -5, 6⟩,
  ⟨-6, 1, 5, -1⟩, ⟨6, -1, -5, 1⟩, ⟨-1, -1, -5, -6⟩, ⟨1, 1, 5, 6⟩,
  ⟨5, 11, 4, 9⟩, ⟨-5, -11, -4, -9⟩, ⟨9, -11, -4, 5⟩, ⟨-9, 11, 4, -5⟩,
  ⟨5, -11, -4, 9⟩, ⟨-5, 11, 4, -9⟩, ⟨9, 11, 4, 5⟩, ⟨-9, -11, -4, -5⟩,
  ⟨-5, -1, 1, 0⟩, ⟨5, 1, -1, 0⟩, ⟨0, 1, -1, -5⟩, ⟨0, -1, 1, 5⟩,
  ⟨-5, 1, -1, 0⟩, ⟨5, -1, 1, 0⟩, ⟨0, -1, 1, -5⟩, ⟨0, 1, -1, 5⟩,
  ⟨6, -11, -1, 2⟩, ⟨-6, 11, 1, -2⟩, ⟨2, 11, 1, 6⟩, ⟨-2, -11, -1, -6⟩,
  ⟨6, 11, 1, 2⟩, ⟨-6, -11, -1, -2⟩, ⟨2, -11, -1, 6⟩, ⟨-2, 11, 1, -6⟩,
  ⟨4, 1, -1, 0⟩, ⟨-4, -1, 1, 0⟩, ⟨0, -1, 1, 4⟩, ⟨0, 1, -1, -4⟩,
  ⟨4, -1, 1, 0⟩, ⟨-4, 1, -1, 0⟩, ⟨0, 1, -1, 4⟩, ⟨0, -1, 1, -4⟩,
  ⟨-3, -7, 1, 2⟩, ⟨3, 7, -1, -2⟩, ⟨2, 7, -1, -3⟩, ⟨-2, -7, 1, 3⟩,
  ⟨-3, 7, -1, 2⟩, ⟨3, -7, 1, -2⟩, ⟨2, -7, 1, -3⟩, ⟨-2, 7, -1, 3⟩,
  ⟨-3, -1, 4, 1⟩, ⟨3, 1, -4, -1⟩, ⟨1, 1, -4, -3⟩, ⟨-1, -1, 4, 3⟩,
  ⟨-3, 1, -4, 1⟩, ⟨3, -1, 4, -1⟩, ⟨1, -1, 4, -3⟩, ⟨-1, 1, -4, 3⟩,
  ⟨4, -7, -5, 9⟩, ⟨-4, 7, 5, -9⟩, ⟨9, 7, 5, 4⟩, ⟨-9, -7, -5, -4⟩,
  ⟨4, 7, 5, 9⟩, ⟨-4, -7, -5, -9⟩, ⟨9, -7, -5, 4⟩, ⟨-9, 7, 5, -4⟩]

def detOne (g : Matrix) : Bool := g.a*g.d-g.b*g.c == 1
def symmetric (A : List Matrix) : Bool :=
  A.all fun g => A.contains (inv g) && A.contains (reflected g) && A.contains (negative g)
def project (A : List Matrix) (π : Matrix → Int × Int) : List (Int × Int) :=
  (A.map π).mergeSort fun p q => decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)

def targets (A : List Matrix) (bilateral : Bool) : List Matrix :=
  A ++ A.flatMap fun g =>
    marks.flatMap fun h => if bilateral then [mul g h,mul h g] else [mul g h]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem marked_sets :
    X.eraseDups.length = 64 ∧ Y.eraseDups.length = 64 ∧
    X.all detOne = true ∧ Y.all detOne = true ∧
    symmetric X = true ∧ symmetric Y = true ∧
    X.all (fun x => !(Y.contains x)) = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem identical_projections :
    project X (fun g => (g.a,g.c)) = project Y (fun g => (g.a,g.c)) ∧
    project X (fun g => (g.b,g.d)) = project Y (fun g => (g.b,g.d)) ∧
    project X (fun g => (g.a,g.b)) = project Y (fun g => (g.a,g.b)) ∧
    project X (fun g => (g.c,g.d)) = project Y (fun g => (g.c,g.d)) := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem right_neighborhoods :
    (targets X false).eraseDups.length = 248 ∧ (targets Y false).eraseDups.length = 240 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
theorem bilateral_neighborhoods :
    (targets X true).eraseDups.length = 368 ∧ (targets Y true).eraseDups.length = 352 := by decide

#print axioms marked_sets
#print axioms identical_projections
#print axioms right_neighborhoods
#print axioms bilateral_neighborhoods

end CayleyGrowth.MarginalTrade
