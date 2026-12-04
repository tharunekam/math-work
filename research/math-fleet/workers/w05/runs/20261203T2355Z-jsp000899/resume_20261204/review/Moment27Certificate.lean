import Std

/-! Kernel evaluation of the local rational inequalities for 27 sites.
The common positive denominator is 1,217,216. The geometric completeness
of the local types is proved in the accompanying mathematical manuscript.
No external LP solver or native_decide is used. -/

namespace Moment27Certificate

def scale : Int := 1217216
def weights : List Int :=
  [0,230836320,608608,1217216,2782208,3260400,3260400,3260400,3521232,
   3260400,3260400,3307824,3260400,3260400,3390816,3651648,4230369,
   4173312,4434144,6671808,4825392,4825392,4777968,4825392,4825392,
   4564560,15022920]
def cost (d : Nat) : Int := weights.getD d 0

/-- m_i is the number of i-site components in the common neighborhood. -/
def edgeCheck (m₁ m₂ m₃ m₄ r s : Nat) : Bool :=
  let k := m₁ + 2*m₂ + 3*m₃ + 4*m₄
  if 0 < r ∧ r ≤ s ∧ k < r ∧ r+s ≤ 27+k then
    let ki : Int := k
    let d : Int := (r+s : Nat)
    let correction : Int :=
      (m₂ : Int)*(521664*ki - 521664 - 86944*d)
      + (m₃ : Int)*(scale*ki - 5216640 - 43472*d)
      + (m₄ : Int)*(scale*ki - 6520800)
      + (if m₁=6 then 782496 else 0)
    decide (scale*ki ≤ cost r + cost s + correction)
  else true

def profileCheck (a b c d : Nat) : Bool :=
  let k := a + 2*b + 3*c + 4*d
  if (a+b+c+d ≤ 3 ∨ b+c+d=0) ∧ (d=0 ∨ k≤6) then
    (List.range 27).all fun r => (List.range 27).all fun s => edgeCheck a b c d r s
  else true

def allEdges : Bool :=
  (List.range 7).all fun a => (List.range 4).all fun b =>
    (List.range 4).all fun c => (List.range 4).all fun d => profileCheck a b c d

def vertexCheck (r : Nat) : Bool :=
  let b := 26-r
  let quota := max r b / 5
  decide (4*(r : Int)*cost r + 4*(b : Int)*cost b + 3*(quota : Int)*scale
      + 6*(r : Int)*(b : Int)*scale ≤ 4*395160480)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem allEdgesPass : allEdges = true := by decide +kernel

theorem allVerticesPass : (List.range 27).all vertexCheck = true := by decide +kernel

theorem strictTripleGap : (27 : Int)*395160480 < 8775*scale := by decide +kernel

#print axioms allEdgesPass
#print axioms allVerticesPass
#print axioms strictTripleGap
end Moment27Certificate
