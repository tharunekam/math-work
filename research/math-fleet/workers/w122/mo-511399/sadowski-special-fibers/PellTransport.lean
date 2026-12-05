import Init

namespace SixInputs.PellTransport

def middle (t : Int) := 12*t+7
def largest (t : Int) := 12*t^2+19*t+8
def scale (t : Int) := 1+largest t*t
def value (a b c x : Int) := (1+a*x)*(1+b*x)*(1+c*x)
def reflectedInput (t : Int) := 16*largest t-8

theorem normIdentity (a b x : Int) :
    (2*a*b*x+a+b)^2 - 4*a*b*((1+a*x)*(1+b*x)) = (b-a)^2 := by
  grind only

theorem squareNorm (a b d e u v x D s : Int)
    (ha : 1+a*x = d*u^2) (hb : 1+b*x = e*v^2) (hD : a*b*d*e = D*s^2) :
    (2*a*b*x+a+b)^2 - D*(2*s*u*v)^2 = (b-a)^2 := by
  have h := normIdentity a b x
  rw [ha, hb] at h
  have h' := congrArg (fun z : Int => 4*z*u^2*v^2) hD
  grind only

theorem factorTransport (t z : Int) :
    let b := middle t
    let c := largest t
    let k := scale t
    let x := t+k*z
    (1+x=(1+t)*(1+(c-b)*z)) ∧
    (1+b*x=(1+b*t)*(1+(c-1)*z)) ∧
    (1+c*x=(1+c*t)*(1+c*z)) := by
  dsimp [middle,largest,scale]
  constructor
  · grind only
  constructor <;> grind only

theorem valueTransport (t z : Int) :
    value 1 (middle t) (largest t) (t+scale t*z) =
      (scale t)^2 * value (largest t-middle t) (largest t-1) (largest t) z := by
  dsimp [value,middle,largest,scale]
  grind only

theorem squareTransport (t z y : Int)
    (h : value (largest t-middle t) (largest t-1) (largest t) z = y^2) :
    value 1 (middle t) (largest t) (t+scale t*z) = (scale t*y)^2 := by
  rw [valueTransport,h]
  grind only

theorem reflectedRoots (t : Int) :
    let c := largest t
    let z := reflectedInput t
    (1+(c-middle t)*z=(48*t^2+52*t+11)^2) ∧
    (1+(c-1)*z=(4*c-3)^2) ∧ (1+c*z=(4*c-1)^2) := by
  dsimp [largest,middle,reflectedInput]
  constructor
  · grind only
  constructor <;> grind only

theorem secondUnit (t : Int) :
    (96*t^3+176*t^2+102*t+17)^2 -
      largest t*(largest t-middle t)*(8*t+6)^2 = 1 := by
  dsimp [middle,largest]
  grind only

theorem tallInput (t : Int) :
    t+scale t*reflectedInput t =
      (16*t^2+20*t+5)*(144*t^3+276*t^2+157*t+24) := by
  dsimp [scale,largest,reflectedInput]
  grind only

#print axioms squareNorm
#print axioms factorTransport
#print axioms valueTransport
#print axioms squareTransport
#print axioms reflectedRoots
#print axioms secondUnit
#print axioms tallInput
end SixInputs.PellTransport
