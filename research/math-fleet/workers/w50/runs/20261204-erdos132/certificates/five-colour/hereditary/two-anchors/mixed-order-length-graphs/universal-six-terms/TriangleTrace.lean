import WeightedTrace
import ThirtyDirections

namespace Erdos132.TriangleTrace
open Erdos132

structure Case where
 a : Int
 q : Int
 i : Nat
 j : Nat
 wi : Nat
 wj : Nat
 v : Int
 t : Nat
 norm : Int
 excess : Int
deriving Repr, DecidableEq

def cases : List Case := [
  ⟨1,-4,4,2,4,1,13,1,16,2⟩,
  ⟨1,-3,3,1,4,1,13,1,31,2⟩,
  ⟨1,-2,4,2,4,1,11,1,31,12⟩,
  ⟨1,-1,4,1,4,2,1,0,61,12⟩,
  ⟨1,1,4,1,4,2,1,0,16,2⟩,
  ⟨1,2,4,1,4,2,1,0,31,6⟩,
  ⟨1,3,4,1,4,2,1,0,16,8⟩,
  ⟨1,4,4,2,4,1,1,0,61,4⟩,
  ⟨2,-4,4,2,4,1,7,1,31,12⟩,
  ⟨2,-3,4,1,4,1,0,0,1,0⟩,
  ⟨2,-2,4,1,4,2,1,0,31,10⟩,
  ⟨2,-1,4,2,4,1,1,0,31,2⟩,
  ⟨2,1,4,1,4,2,1,0,31,4⟩,
  ⟨2,2,4,2,4,2,0,0,1,0⟩,
  ⟨2,3,4,2,4,1,1,0,31,6⟩,
  ⟨2,4,4,1,4,2,11,1,16,20⟩,
  ⟨3,-4,4,2,4,1,11,1,16,20⟩,
  ⟨3,-3,4,1,4,2,1,0,31,6⟩,
  ⟨3,-2,4,1,4,1,0,0,1,0⟩,
  ⟨3,-1,4,2,4,1,1,0,31,4⟩,
  ⟨3,1,4,1,4,2,1,0,31,2⟩,
  ⟨3,2,4,2,4,1,1,0,31,10⟩,
  ⟨3,3,4,2,4,2,0,0,1,0⟩,
  ⟨3,4,4,1,4,2,7,1,31,12⟩,
  ⟨4,-4,4,1,4,2,1,0,61,4⟩,
  ⟨4,-3,4,2,4,1,1,0,16,8⟩,
  ⟨4,-2,4,2,4,1,1,0,31,6⟩,
  ⟨4,-1,4,2,4,1,1,0,16,2⟩,
  ⟨4,1,4,2,4,1,1,0,61,12⟩,
  ⟨4,2,4,1,4,2,11,1,31,12⟩,
  ⟨4,3,3,2,4,2,13,1,31,2⟩,
  ⟨4,4,4,1,4,2,13,1,16,2⟩]

def indices : List (Int × Int) :=
  [1,2,3,4].flatMap fun a => ([-4,-3,-2,-1,1,2,3,4] : List Int).map fun q => (a,q)

def sites (c : Case) : List (List Int) := [[],[0],[5],[c.a],[c.a,c.a+c.q+15]]

def diff (c : Case) (i j : Nat) : List Int :=
  (sites c).getD i [] ++ (((sites c).getD j []).map (fun d => d+15))

def zeros : List Int := [0,0,0,0,0,0,0,0]
def add (u v : List Int) := List.zipWith (fun a b => a+b) u v

def multiply (u v : List Int) : List Int :=
  (List.range 8).foldl (fun sum i =>
    (List.range 8).foldl (fun s j => add s ((ThirtyDirections.power (i+j)).map
      (fun k => (u.getD i 0)*(v.getD j 0)*k))) sum) zeros

def norm (w : List Int) : List Int :=
  ([1,7,11,13,17,19,23,29] : List Int).foldl (fun acc h =>
    multiply acc (w.foldl (fun s k => add s (ThirtyDirections.ray (h*k))) zeros))
    (ThirtyDirections.power 0)

def check (c : Case) : Bool :=
  let W := diff c c.wi c.wj
  let T := WeightedTrace.weighted c.t 30 c.v
  norm W == [c.norm,0,0,0,0,0,0,0] &&
    if c.norm=1 then
      c.wi==4 && (c.wj==1 || c.wj==2) &&
      (let b := (if c.wj=1 then 0 else 5) - c.a
       decide (0 < b*c.q ∧ -5<b ∧ b<5 ∧ -5<c.q ∧ c.q<5))
    else
      decide (1 < c.norm ∧ c.j<c.i ∧ c.i<5 ∧ c.wj<c.wi ∧ c.wi<5 ∧ 0<c.excess) &&
      WeightedTrace.shape (diff c c.i c.j) T - WeightedTrace.shape W T == c.excess

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem all_angles : cases.map (fun c => (c.a,c.q)) = indices := by decide +kernel

theorem all_32_obstructions : cases.all check = true := by decide +kernel

#print axioms all_angles
#print axioms all_32_obstructions
end Erdos132.TriangleTrace
