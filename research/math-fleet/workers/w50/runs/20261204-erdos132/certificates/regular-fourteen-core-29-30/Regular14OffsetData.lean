import Init

namespace Erdos132.RegularFourteenOffsets

/-- Coefficients in Z[T]/(T^3 - T^2 - 2*T + 1). -/
structure Cubic where
  a : Int
  b : Int
  c : Int
deriving DecidableEq, Repr

namespace Cubic

def constant (x : Int) : Cubic := ⟨x, 0, 0⟩
def add (x z : Cubic) : Cubic := ⟨x.a+z.a, x.b+z.b, x.c+z.c⟩
def neg (x : Cubic) : Cubic := ⟨-x.a, -x.b, -x.c⟩
def sub (x z : Cubic) : Cubic := add x (neg z)

def mul (x z : Cubic) : Cubic :=
  let c0 := x.a*z.a
  let c1 := x.a*z.b + x.b*z.a
  let c2 := x.a*z.c + x.b*z.b + x.c*z.a
  let c3 := x.b*z.c + x.c*z.b
  let c4 := x.c*z.c
  ⟨c0-c3-c4, c1+2*c3+c4, c2+c3+3*c4⟩

def sq (x : Cubic) : Cubic := mul x x

def adj (x : Cubic) : Cubic :=
  let d := x.a+2*x.c
  let e := 2*x.b+x.c
  let f := x.b+x.c
  let g := x.a+x.b+3*x.c
  ⟨d*g-e*f, e*x.c-x.b*g, x.b*f-d*x.c⟩

def norm (x : Cubic) : Int := (mul x (adj x)).a

end Cubic

/-- The seven squared chords in increasing order, with index starting at zero. -/
def old : Nat → Cubic
  | 0 => ⟨2,-1,0⟩
  | 1 => ⟨4,0,-1⟩
  | 2 => ⟨3,1,-1⟩
  | 3 => ⟨1,-1,1⟩
  | 4 => ⟨0,0,1⟩
  | 5 => ⟨2,1,0⟩
  | _ => ⟨4,0,0⟩

/-- Squares of the three positive half-angle chord coefficients. -/
def halfSq : Nat → Cubic
  | 0 => ⟨2,1,0⟩
  | 1 => ⟨1,-1,1⟩
  | _ => ⟨4,0,-1⟩

inductive Factor where
  | line (c b : Cubic)
  | quad (c b a : Cubic)
deriving Repr

def skip (i k : Nat) : Nat := if k < i then k else k+1

def factor (i k : Nat) : Factor :=
  let l := old i
  let d := Cubic.sub l (Cubic.constant 1)
  if k < 6 then .line (Cubic.neg (old (skip i k))) l
  else if k = 6 then .line (Cubic.constant (-1)) d
  else .quad (Cubic.constant 1) (Cubic.sub (Cubic.mul (Cubic.constant (-2)) d)
                                           (halfSq (k-7))) (Cubic.sq d)

def lineQuad (c b h e d : Cubic) : Cubic :=
  Cubic.add (Cubic.sub (Cubic.mul d (Cubic.sq c)) (Cubic.mul e (Cubic.mul c b)))
            (Cubic.mul h (Cubic.sq b))

def resultant : Factor → Factor → Cubic
  | .line c b, .line h e => Cubic.sub (Cubic.mul b h) (Cubic.mul c e)
  | .line c b, .quad h e d => lineQuad c b h e d
  | .quad h e d, .line c b => lineQuad c b h e d
  | .quad c b a, .quad h e d =>
      Cubic.sub (Cubic.sq (Cubic.sub (Cubic.mul a h) (Cubic.mul c d)))
        (Cubic.mul (Cubic.sub (Cubic.mul a e) (Cubic.mul b d))
                   (Cubic.sub (Cubic.mul b h) (Cubic.mul c e)))

def cell (i j k l : Nat) : Bool :=
  decide ((resultant (factor i k) (factor j l)).norm ≠ 0)

def block (i j : Nat) : Bool :=
  (List.range 10).all fun k => (List.range 10).all fun l => cell i j k l

def row (i : Nat) : Bool :=
  (List.range 7).all fun j => decide (j ≤ i) || block i j

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row_0 : row 0 = true := by decide +kernel
theorem row_1 : row 1 = true := by decide +kernel
theorem row_2 : row 2 = true := by decide +kernel
theorem row_3 : row 3 = true := by decide +kernel
theorem row_4 : row 4 = true := by decide +kernel
theorem row_5 : row 5 = true := by decide +kernel
theorem row_6 : row 6 = true := by decide +kernel

#print axioms row_0
#print axioms row_1
#print axioms row_2
#print axioms row_3
#print axioms row_4
#print axioms row_5
#print axioms row_6

end Erdos132.RegularFourteenOffsets
