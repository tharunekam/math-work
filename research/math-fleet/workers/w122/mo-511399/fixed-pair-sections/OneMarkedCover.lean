import Init.Data.Int.Lemmas

namespace W122.OneMarkedCover

def numerator (t k l : Int) : Int := (t^2*l-k)^2
def denominatorFactor (t k l : Int) : Int := 4*t*(t*l+k)*(t+1)

def orderEight (t k l : Int) : Int :=
  (numerator t k l)^2-k*l*(denominatorFactor t k l)^2

def orderSix (t k l : Int) : Int :=
  let A:=numerator t k l
  let B:=denominatorFactor t k l
  3*A^4+4*(l+k)*A^3*B+6*k*l*A^2*B^2-k^2*l^2*B^4

def residual (k l : Int) : Int :=
  (39)*k^6*l^0 + (630)*k^5*l^1 + (-1107351)*k^4*l^2 + (-7497036)*k^3*l^3 + (-29264247)*k^2*l^4 + (-46674954)*k^1*l^5 + (-16120377)*k^0*l^6

theorem thirdInputFactor (k l : Int) :
    orderSix 3 k l=(k-l)*(5*k+27*l)*residual k l := by
  unfold orderSix numerator denominatorFactor residual
  grind

/-- Tests all projective points (r:1) and (1:0) over the indicated prime field. -/
def rootless (p : Nat) (f : Int → Int → Int) : Bool :=
  f 1 0 % (p:Int) != 0 &&
    (List.range p).all (fun r => f (r:Int) 1 % (p:Int) != 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem allTests :
    rootless 3 (orderEight 1) && rootless 5 (orderEight 2) &&
    rootless 5 (orderEight 3) && rootless 3 (orderEight 4) &&
    rootless 7 (orderEight 5) && rootless 19 (orderSix 1) &&
    rootless 79 (orderSix 2) && rootless 5 residual &&
    rootless 23 (orderSix 4) && rootless 59 (orderSix 5) := by decide

#print axioms thirdInputFactor
#print axioms allTests
end W122.OneMarkedCover
