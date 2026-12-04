import Std

/-! Kernel evaluation of the local rational inequalities for 26 sites.
The common positive denominator is 2,851,200. The geometric completeness
of the local types is proved in the accompanying mathematical manuscript.
No external LP solver or native_decide is used. -/

namespace Moment26Certificate

def scale : Int := 2851200
def weights : List Int :=
  [0,0,1425600,2851200,5714900,8269100,9338300,10585700,12877875,9665000,
   7843140,7225200,7157700,7484400,8019000,8553600,9088200,9622800,10157400,
   10692000,11018700,10951200,10333260,8877960,7056100,33761016]
def cost (d : Nat) : Int := weights.getD d 0

/-- m_i is the number of i-site components in the common neighborhood. -/
def edgeCheck (m₁ m₂ m₃ m₄ r s : Nat) : Bool :=
  let k := m₁ + 2*m₂ + 3*m₃ + 4*m₄
  if 0 < r ∧ r ≤ s ∧ k < r ∧ r+s ≤ 26+k then
    let ki : Int := k
    let d : Int := (r+s : Nat)
    let correction : Int :=
      (m₂ : Int)*(1069200*ki - 1069200 - 178200*d)
      + (m₃ : Int)*(1782000*ki - 5405400 - 148500*d)
      + (m₄ : Int)*(scale*ki - 15935400 + 67500*d)
      + (if m₁=6 then 2791800 else 0)
    decide (scale*ki ≤ cost r + cost s + correction)
  else true

def profileCheck (a b c d : Nat) : Bool :=
  let k := a + 2*b + 3*c + 4*d
  if (a+b+c+d ≤ 3 ∨ b+c+d=0) ∧ (d=0 ∨ k≤6) then
    (List.range 26).all fun r => (List.range 26).all fun s => edgeCheck a b c d r s
  else true

def allEdges : Bool :=
  (List.range 7).all fun a => (List.range 4).all fun b =>
    (List.range 4).all fun c => (List.range 4).all fun d => profileCheck a b c d

def vertexCheck (r : Nat) : Bool :=
  let b := 25-r
  let quota := max r b / 5
  decide (2*(r : Int)*cost r + 2*(b : Int)*cost b + 2*2115000*(quota : Int)
      + 3*(r : Int)*(b : Int)*scale ≤ 2*854600400)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem allEdgesPass : allEdges = true := by decide +kernel

theorem allVerticesPass : (List.range 26).all vertexCheck = true := by decide +kernel

theorem strictTripleGap : (26 : Int)*854600400 < 7800*scale := by decide +kernel

#print axioms allEdgesPass
#print axioms allVerticesPass
#print axioms strictTripleGap
end Moment26Certificate
