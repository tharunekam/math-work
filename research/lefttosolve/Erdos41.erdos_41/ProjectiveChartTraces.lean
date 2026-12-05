module

prelude
public import Init

@[expose] public section
namespace Erdos41.ProjectiveChartTraces

/-- Base-p digits in the coefficient field Fp[Z]/f; the leading monic
coefficient of f is implicit and low-degree coordinates come first. -/
def addDigits (p : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,y => ((x%p+y%p)%p)+p*addDigits p n (x/p) (y/p)

private def shiftDigits (p top : Nat) : List Nat → Nat → Nat → Nat
  | [],_,_ => 0
  | c::cs,v,carry => ((carry+p-(top*c)%p)%p)+p*shiftDigits p top cs (v/p) (v%p)

def timesZ (p : Nat) (f : List Nat) (v : Nat) : Nat :=
  shiftDigits p (v/p^(f.length-1)) f v 0

structure Coeff where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
deriving DecidableEq

def step (p : Nat) (f : List Nat) (x : Coeff) : Coeff :=
  let w := timesZ p f x.c3
  ⟨w,addDigits p f.length x.c0 w,x.c1,x.c2⟩

structure Trace where
  current : Coeff
  plane : List Nat
  firstScalar : Option Nat
deriving DecidableEq

/-- The state after n transitions: plane members strictly below n,
earliest nonidentity-time scalar through n, and the current residue. -/
def trace (p : Nat) (f : List Nat) : Nat → Trace
  | 0 => ⟨⟨1,0,0,0⟩,[],none⟩
  | n+1 =>
    let prev := trace p f n
    let x := prev.current
    let next := step p f x
    let points := if x.c2=0 ∧ x.c3=0 then n::prev.plane else prev.plane
    let scalar := if prev.firstScalar.isNone ∧ next.c0≠0 ∧ next.c1=0 ∧ next.c2=0 ∧ next.c3=0
      then some (n+1) else prev.firstScalar
    ⟨next,points,scalar⟩

def valid (xs : List Nat) : Bool :=
  ((xs.zipIdx 1).all fun p => decide (p.1≤p.2^3))

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- For Z³+Z²+1 over F2, all nine trace members and the first scalar return. -/
theorem eight :
    (trace 2 [1,0,1] 585).plane.reverse=[0,1,4,16,39,64,156,256,439] ∧
    (trace 2 [1,0,1] 585).firstScalar=some 585 ∧
    (trace 2 [1,0,1] 585).current=⟨2,0,0,0⟩ ∧
    valid [0,1,4,16,39,64,156,256,439]=true := by decide +kernel

/-- For Z²+Z+2 over F3, all ten trace members and the first scalar return. -/
theorem nine :
    (trace 3 [2,1] 820).plane.reverse=[0,1,4,13,40,102,121,273,307,364] ∧
    (trace 3 [2,1] 820).firstScalar=some 820 ∧
    (trace 3 [2,1] 820).current=⟨6,0,0,0⟩ ∧
    valid [0,1,4,13,40,102,121,273,307,364]=true := by decide +kernel

/-- The putative five-point characteristic-13 generator is already scalar
at half the required period 2380. -/
theorem thirteen_half :
    (trace 13 [4] 1190).current=⟨2,0,0,0⟩ := by decide +kernel

end Erdos41.ProjectiveChartTraces
#print axioms Erdos41.ProjectiveChartTraces.eight
#print axioms Erdos41.ProjectiveChartTraces.nine
#print axioms Erdos41.ProjectiveChartTraces.thirteen_half
