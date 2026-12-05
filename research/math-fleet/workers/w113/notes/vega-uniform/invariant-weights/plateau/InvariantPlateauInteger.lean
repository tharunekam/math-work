import Init
import C00PrimitiveGuard

namespace VegaPlateauInteger
open VegaC00Primitive (bit rowMask)

noncomputable section

structure Aff where
  c : Int
  s : Int

structure Poly where
  a : Int
  b : Int
  c : Int

structure Row where
  residual : Aff
  slack : Aff
  gap : Poly

def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => intSum n f + f n

def Aff.sub (u v : Aff) : Aff := ⟨u.c-v.c,u.s-v.s⟩

def capacity : Nat → Aff
  | 0 | 3 | 11 | 12 => ⟨0,4⟩
  | 1 | 2 | 7 | 10 => ⟨4,-4⟩
  | 4 => ⟨4,0⟩
  | _ => ⟨5,0⟩

def full (m i : Nat) : Aff := if bit m i then capacity i else ⟨0,0⟩

def residual (m : Nat) : Aff :=
  ⟨20 - intSum 13 (fun i => (full m i).c), -intSum 13 (fun i => (full m i).s)⟩

def selected (p m i : Nat) : Aff := if i=p then residual m else full m i

/-- Each physical edge appears exactly once. -/
def edgeSum (f : Nat → Nat → Int) : Int :=
  intSum 13 fun j => intSum j fun i => if bit (rowMask i) j then f i j else 0

def row (p m : Nat) : Row :=
  let z := selected p m
  ⟨residual m, (capacity p).sub (residual m),
   ⟨edgeSum (fun i j => (z i).c*(z j).c)-30,
    edgeSum (fun i j => (z i).c*(z j).s+(z j).c*(z i).s),
    edgeSum (fun i j => (z i).s*(z j).s)⟩⟩

/-- Evaluation at t=y/240, multiplied by 240. -/
def num (u : Aff) (y : Int) : Int := 240*u.c + y*u.s

/-- Twice the polarized gap multiplied by 240² at both arguments. -/
def control (q : Poly) (l h : Int) : Int :=
  2*240*240*q.a + 240*(l+h)*q.b + 2*l*h*q.c

def excluded (u : Aff) (l h : Int) : Bool :=
  decide (num u l ≤ 0 ∧ num u h ≤ 0 ∧ (num u l < 0 ∨ num u h < 0))

def pointCheck (r : Row) (y : Int) : Bool :=
  decide (num r.residual y < 0 ∨ num r.slack y < 0 ∨ 0 ≤ control r.gap y y)

def cellCheck (r : Row) (l h : Int) : Bool :=
  excluded r.residual l h || excluded r.slack l h ||
    decide (0 ≤ control r.gap l l ∧ 0 ≤ control r.gap l h ∧ 0 ≤ control r.gap h h)

def exceptional (q : Poly) : Bool := decide (q.a=4 ∧ q.b=(-40) ∧ q.c=(-16))

def verified (r : Row) : Bool :=
  exceptional r.gap ||
    (pointCheck r 0 && pointCheck r 15 && pointCheck r 20 && pointCheck r 24 &&
     cellCheck r 0 15 && cellCheck r 15 20 && cellCheck r 20 24)

def checked (p m : Nat) : Bool := bit m p || verified (row p m)

end
end VegaPlateauInteger
