module
prelude
public import Init.Prelude
public section
namespace Erdos132.SixSingletonRawEdges

/-- Coordinates are doubled. An entry represents a+b*sqrt(3). -/
structure Number where
  a : Nat
  b : Nat

structure Place where
  x : Number
  y : Number

/-- A raw coefficient value is (p-q)+(r-s)*sqrt(3). -/
structure Coeff where
  p : Nat
  q : Nat
  r : Nat
  s : Nat

def plus (x y : Nat) : Nat := Nat.add x y
def times (x y : Nat) : Nat := Nat.mul x y

def oneSquare (x y : Number) : Coeff :=
  ⟨plus (plus (times x.a x.a) (times y.a y.a))
      (times 3 (plus (times x.b x.b) (times y.b y.b))),
   plus (times 2 (times x.a y.a)) (times 6 (times x.b y.b)),
   times 2 (plus (times x.a x.b) (times y.a y.b)),
   times 2 (plus (times x.a y.b) (times y.a x.b))⟩

def square (x y : Place) : Coeff :=
  let h := oneSquare x.x y.x
  let k := oneSquare x.y y.y
  ⟨plus h.p k.p, plus h.q k.q, plus h.r k.r, plus h.s k.s⟩

/-- The actual squared length has numerator constant−radical*sqrt(3) over 4. -/
def Row (x y : Place) (constant radical : Nat) : Prop :=
  let z := square x y
  And (Eq z.p (plus z.q constant)) (Eq z.s (plus z.r radical))

def A : Place := ⟨⟨0,0⟩,⟨0,0⟩⟩
def B : Place := ⟨⟨2,0⟩,⟨0,0⟩⟩
def C : Place := ⟨⟨0,0⟩,⟨2,0⟩⟩
def D : Place := ⟨⟨2,0⟩,⟨2,0⟩⟩
def Y : Place := ⟨⟨1,0⟩,⟨0,1⟩⟩
def Z : Place := ⟨⟨0,1⟩,⟨1,0⟩⟩

theorem rowAB : Row A B 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowAC : Row A C 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowAD : Row A D 8 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowAY : Row A Y 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowAZ : Row A Z 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowBC : Row B C 8 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowBD : Row B D 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowBY : Row B Y 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowBZ : Row B Z 8 4 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowCD : Row C D 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowCY : Row C Y 8 4 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowCZ : Row C Z 4 0 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowDY : Row D Y 8 4 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowDZ : Row D Z 8 4 := And.intro (Eq.refl _) (Eq.refl _)
theorem rowYZ : Row Y Z 8 4 := And.intro (Eq.refl _) (Eq.refl _)

end Erdos132.SixSingletonRawEdges
#print axioms Erdos132.SixSingletonRawEdges.rowAB
#print axioms Erdos132.SixSingletonRawEdges.rowAC
#print axioms Erdos132.SixSingletonRawEdges.rowAD
#print axioms Erdos132.SixSingletonRawEdges.rowAY
#print axioms Erdos132.SixSingletonRawEdges.rowAZ
#print axioms Erdos132.SixSingletonRawEdges.rowBC
#print axioms Erdos132.SixSingletonRawEdges.rowBD
#print axioms Erdos132.SixSingletonRawEdges.rowBY
#print axioms Erdos132.SixSingletonRawEdges.rowBZ
#print axioms Erdos132.SixSingletonRawEdges.rowCD
#print axioms Erdos132.SixSingletonRawEdges.rowCY
#print axioms Erdos132.SixSingletonRawEdges.rowCZ
#print axioms Erdos132.SixSingletonRawEdges.rowDY
#print axioms Erdos132.SixSingletonRawEdges.rowDZ
#print axioms Erdos132.SixSingletonRawEdges.rowYZ
