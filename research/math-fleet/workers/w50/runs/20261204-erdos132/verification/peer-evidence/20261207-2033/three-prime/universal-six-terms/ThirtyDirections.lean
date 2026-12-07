import Init

namespace Erdos132.ThirtyDirections
abbrev V := List Int

/-- Multiplication by X modulo X⁸+X⁷−X⁵−X⁴−X³+X+1. -/
def step : V → V
  | [a,b,c,d,e,f,g,h] => [-h,a-h,b,c+h,d+h,e+h,f,g-h]
  | _ => []

def power : Nat → V
  | 0 => [1,0,0,0,0,0,0,0]
  | n+1 => step (power n)

def ray (t : Int) : V := power ((t % 30).toNat)
def sub (v w : V) : V := List.zipWith (fun a b => a-b) v w

def phase (b q : Int) (s : Nat) : Bool :=
  sub (sub (ray 0) (ray b)) (ray q) ==
    sub (sub (ray (s:Int)) (ray ((s:Int)-b))) (ray ((s:Int)-q))

def angles : List Int := [-4,-3,-2,-1,1,2,3,4]

def census : List (Int × Int × Nat) :=
  angles.flatMap fun b => angles.flatMap fun q =>
    if b+q=0 then [] else ((List.range 30).filter (phase b q)).map fun s => (b,q,s)

def expected : List (Int × Int × Nat) :=
  [(-4,2,25),(-4,3,27),(-3,-2,21),(-3,4,3),(-2,-3,21),(-2,4,5),
   (2,-4,25),(2,3,9),(3,-4,27),(3,2,9),(4,-3,3),(4,-2,5)]

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem exact_census : census = expected := by decide +kernel

theorem admissible_census :
    (expected.filter (fun e => decide (e.1*e.2.1<0))) =
    [(-4,2,25),(-4,3,27),(-3,4,3),(-2,4,5),(2,-4,25),(3,-4,27),(4,-3,3),(4,-2,5)] := by
  decide +kernel

#print axioms exact_census
#print axioms admissible_census
end Erdos132.ThirtyDirections
