prelude
import Init.Data.Int.Basic
import Init.Data.List.Basic

namespace MO515077.ThreeTrace

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
deriving BEq

def canon (x : Mat) : Mat :=
  if x.c < 0 ∨ (x.c = 0 ∧ x.a < 0) then ⟨-x.a,-x.b,-x.c,-x.d⟩ else x

def turn (x : Mat) : Mat := canon ⟨x.b,-x.a,x.d,-x.c⟩

def moves (x : Mat) : List Mat :=
  [x,canon ⟨x.a,x.a+x.b,x.c,x.c+x.d⟩,canon ⟨x.a,x.b-x.a,x.c,x.d-x.c⟩,turn x]

def nearZero (z : Int) : Bool := z == 0 || z == 1 || z == -1

def upper (x : Mat) : Bool := x.c == 0 && nearZero (x.a+x.d)

def available (x : Mat) : Bool := !(upper x || upper (turn x))

def distinct (xs : List Mat) : List Mat :=
  xs.foldl (fun acc x => if acc.any (fun y => x == y) then acc else x::acc) []

def bounded (v : Int) : Bool := decide (-4 ≤ v ∧ v ≤ 4)

def validSource (tau : Int) (x : Mat) : Bool :=
  x == canon x && x.c != 0 && nearZero (x.a+x.d) && x.a*x.d-x.b*x.c == tau &&
  bounded x.a && bounded x.b && bounded x.c && bounded x.d

noncomputable def hall (tau : Int) (B : List Mat) (k m : Nat) : Bool :=
  B.length == k && (distinct B).length == k && B.all (validSource tau) &&
  (distinct ((B.flatMap moves).filter available)).length == m && decide (m < 2*k)

def B6 : List Mat := [⟨1,2,2,-2⟩,⟨-1,3,2,0⟩,⟨1,3,2,0⟩,⟨-2,1,2,2⟩,⟨-1,2,2,2⟩,⟨2,1,2,-2⟩]

theorem obstruction_6 : hall (-6) B6 6 10 = true := by decide
#print axioms obstruction_6

def B4 : List Mat := [⟨-1,1,2,2⟩,⟨-1,2,2,0⟩,⟨1,1,2,-2⟩,⟨1,2,2,0⟩]

theorem obstruction_4 : hall (-4) B4 4 6 = true := by decide
#print axioms obstruction_4

def B2 : List Mat := [⟨-1,1,1,1⟩,⟨-1,2,1,0⟩,⟨2,0,1,-1⟩,⟨-2,0,1,1⟩,⟨0,1,2,1⟩,⟨0,1,2,-1⟩,⟨1,0,2,-2⟩,⟨-1,1,2,0⟩,⟨1,1,1,-1⟩,⟨1,2,1,0⟩,⟨0,2,1,1⟩,⟨0,2,1,0⟩,⟨0,2,1,-1⟩,⟨1,0,1,-2⟩,⟨-1,0,1,2⟩,⟨1,1,2,0⟩,⟨0,1,2,0⟩,⟨-1,0,2,2⟩]

theorem obstruction_2 : hall (-2) B2 18 28 = true := by decide
#print axioms obstruction_2

def B1 : List Mat := [⟨1,0,1,-1⟩,⟨1,1,1,0⟩,⟨-1,0,1,1⟩,⟨-1,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,-1⟩]

theorem obstruction_1 : hall (-1) B1 7 10 = true := by decide
#print axioms obstruction_1

theorem lift_two_copies {A B M : Type} (reduce : A → B)
    (run : M → A → A) (act : M → B → B) (label : B × Bool → M)
    (region : B → Prop)
    (commutes : ∀ m x, reduce (run m x) = act m (reduce x))
    (cancel : ∀ m {x y}, run m x = run m y → x = y)
    (base : ∀ {x y : B} {i j : Bool}, region x → region y →
      act (label (x,i)) x = act (label (y,j)) y → (x,i) = (y,j))
    {x y : A} {i j : Bool} (hx : region (reduce x)) (hy : region (reduce y))
    (e : run (label (reduce x,i)) x = run (label (reduce y,j)) y) : x = y ∧ i = j :=
  let eb := (commutes _ _).symm.trans ((congrArg reduce e).trans (commutes _ _))
  let b := base hx hy eb
  let marks := congrArg label b
  ⟨cancel _ (e.trans ((congrArg (fun m => run m y) marks).symm)), congrArg Prod.snd b⟩

#print axioms lift_two_copies

end MO515077.ThreeTrace
