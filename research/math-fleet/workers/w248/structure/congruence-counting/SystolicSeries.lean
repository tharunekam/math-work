import Lean
open Lean Grind
set_option maxHeartbeats 1500000

namespace MO515077.SystolicSeries

/-- The half-cut Cayley identity, valid even when the first matrix is singular. -/
theorem cut_square (a b c d e f g h : Int) :
    let t := a*e+b*g+c*f+d*h
    let k := e*h-f*g
    (e*a+f*c)*e+(e*b+f*d)*g-t*e = -k*d ∧
    (e*a+f*c)*f+(e*b+f*d)*h-t*f = k*b ∧
    (g*a+h*c)*e+(g*b+h*d)*g-t*g = k*c ∧
    (g*a+h*c)*f+(g*b+h*d)*h-t*h = -k*a := by
  dsimp
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- Algebraic difference used to distinguish adjacent and nonadjacent exponent variables. -/
theorem edge_coefficient (x y q : Int) (h : x*y-q= -1) :
    q*x*y-q^2= -q := by
  calc
    _ = q*(x*y-q) := by grind
    _ = _ := by rw [h] <;> grind

def bit (mask i : Nat) : Nat := mask / 2^i % 2

def tripleCounts (mask : Nat) : Nat × Nat × Nat :=
  (List.range 6).foldl (fun (s : Nat × Nat × Nat) i =>
    let a := bit mask i
    let b := bit mask ((i+1)%6)
    if a≠b then (s.1,s.2.1,s.2.2+1)
    else if a=0 then (s.1+1,s.2.1,s.2.2)
    else (s.1,s.2.1+1,s.2.2)) (0,0,0)

def term (x y z : Int) (v : List Int) (mask : Nat) : Int :=
  let (n,k,j) := tripleCounts mask
  x^n*y^k*z^j * ((List.range 6).map fun i =>
    if bit mask i=1 then v.getD i 1 else 1).prod

def cyc (x y z : Int) (v : List Int) : Int :=
  ((List.range 64).map fun mask => term x y z v mask).sum

/-- Finite exact grid for the three-height exceptional trace factor. -/
def exceptionalCheck (xs : List Int) : Bool :=
  match xs with
  | [u,v,w] =>
    let x : Int := 2
    let y : Int := -3
    let z : Int := 1
    (cyc x y z [u,v,w,u,w,v] - cyc x y z [u,v,w,v,u,w]) ==
      z^2*(x*y-z^2)^2*(u-w)*(v^2-u*w)
  | _ => false

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem exceptional_integer_grid :
    ([[-1,0,1],[0,2,4],[1,2,4],[4,-2,1],[2,3,-1]] : List (List Int)).all exceptionalCheck = true := by decide

theorem nonunit_transition (u v : Int) :
    (u+3*v)*u-v*v = u^2+3*u*v-v^2 := by grind

end MO515077.SystolicSeries

#print axioms MO515077.SystolicSeries.cut_square
#print axioms MO515077.SystolicSeries.edge_coefficient
#print axioms MO515077.SystolicSeries.exceptional_integer_grid
#print axioms MO515077.SystolicSeries.nonunit_transition
