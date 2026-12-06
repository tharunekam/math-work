import Init

namespace Erdos41.EndpointTripleMomentNumerics

-- The represented real variables are z = x / 10^6 and t = 6 * n / 10^9.
def q : Int := 1000000
def h : Int := 1000000000

def poly (n x : Int) : Int :=
  let t := 6*n
  324*t*t*q^3 - 324*(t+h)*h*q^2*x + (36*t+198*h)*h*q*x^2 - 23*h^2*x^3

def derivative (n x : Int) : Int :=
  let t := 6*n
  (-324)*(t+h)*h*q^2 + 2*(36*t+198*h)*h*q*x - 69*h^2*x^2

def endpoints : List Int := [0, 2000000, 2500000, 2531250, 2539062, 2542968, 2543456, 2543944, 2544921, 2546875, 2562500, 2625000, 2750000, 3000000, 4000000]

def positiveIntervals (n : Int) : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: more =>
    let first := 3*poly n a
    let last := 3*poly n b
    decide (a < b ∧ 0 < first ∧ 0 < first + (b-a)*derivative n a ∧
      0 < last - (b-a)*derivative n b ∧ 0 < last) && positiveIntervals n (b :: more)

theorem upper_bernstein : positiveIntervals 280123409 endpoints = true := by decide +kernel
theorem covers_range : endpoints.head? = some 0 ∧ endpoints.getLast? = some (4*q) := by decide +kernel
theorem lower_witness : poly 280123408 2543046 < 0 := by decide +kernel

#print axioms upper_bernstein
#print axioms covers_range
#print axioms lower_witness

end Erdos41.EndpointTripleMomentNumerics
