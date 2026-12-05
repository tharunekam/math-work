import Std

namespace BSDResearch.CM32

/-- Polynomial multiplication by (1 - q^step)^2, truncated to the given vector. -/
def etaFactor (v : Array Int) (step : Nat) : Array Int :=
  (List.range v.size).toArray.map fun n =>
    v[n]! - (if step ≤ n then 2 * v[n - step]! else 0) +
      (if 2 * step ≤ n then v[n - 2 * step]! else 0)

/-- The coefficients of eta(4z)^2 eta(8z)^2 from degree zero through N. -/
def etaCoefficients (N : Nat) : Array Int :=
  let q := (List.range (N+1)).toArray.map fun n => if n = 1 then (1 : Int) else 0
  let a := (List.range (N/4)).foldl (fun v m => etaFactor v (4*(m+1))) q
  (List.range (N/8)).foldl (fun v m => etaFactor v (8*(m+1))) a

/-- Counts affine y-coordinates by their square modulo p, then counts y² = x³ - x.
The point at infinity cancels the 1 in the trace p+1-#E(F_p). -/
def pointCountTrace (p : Nat) : Int :=
  let squares := (List.range p).foldl
    (fun (a : Array Nat) y => a.modify (y*y % p) (· + 1)) (Array.replicate p 0)
  let affine := (List.range p).foldl (fun a x => a + squares[(x^3-x)%p]!) 0
  (p : Int) - (affine : Int)

def primesThrough (N : Nat) : List Nat :=
  (List.range (N+1)).filter fun p =>
    decide (2 ≤ p) && (List.range (p-2)).all (fun d => p % (d+2) != 0)

def primePowerCoeff (p : Nat) (a : Int) : Nat → Int
  | 0 => 1
  | 1 => a
  | k + 2 => a * primePowerCoeff p a (k+1) - (p : Int) * primePowerCoeff p a k

/-- The reciprocal Euler product with bad factor 1 at 2, and the point-count
factor 1-a_p*T+p*T² at every odd prime. -/
def ellipticCoefficients (N : Nat) : Array Int :=
  let traces := ((primesThrough N).filter (· != 2)).map (fun p => (p, pointCountTrace p))
  (List.range (N+1)).toArray.map fun n =>
    if n == 0 || n % 2 == 0 then 0
    else traces.foldl (fun acc (p,a) =>
      if n % p != 0 then acc else
        let v := ((List.range (Nat.log2 n)).filter (fun i => n % (p^(i+1)) == 0)).length
        acc * primePowerCoeff p a v) 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cm32_coefficients_through_128 :
    etaCoefficients 128 = ellipticCoefficients 128 := by decide_cbv

end BSDResearch.CM32

#print axioms BSDResearch.CM32.cm32_coefficients_through_128
