module
prelude
public import HomogeneousSign

@[expose] public section
namespace Erdos41.RmsRationalCell
open HomogeneousSign

/-- Coefficients of 4^15 times the test polynomial in increasing order. -/
def momentPolynomial : List Int := [1073741824,536870912,-134217728,-469762048,-310378496,96468992,347078656,239599616,-79069184,-287653888,-202108928,68581376,250990336,178030976,-61389728,-225505648,-311175824,2314538576,-15488277584,66877842512,-193571817296,403723638032,-624041741648,722443862192,-628543204016,409571467760,-197299382000,68331942000,-16126873200,2326762800,-155117520]

def fieldNum : Nat := ((2:Nat)^30-1)^2
def fieldDen : Nat := (2:Nat)^60
def oddProduct : Nat := ((List.range 31).map (fun i => 2*i+1)).prod
def common : Nat := 4^15*oddProduct*fieldDen^60

def cellCoefficients : List Int := (List.range 31).map fun i =>
  let geometric := ((List.range (2*i+1)).map (fun e => fieldNum^e*fieldDen^(2*i-e))).sum
  (momentPolynomial[i]?.getD 0) * ((oddProduct/(2*i+1)*fieldDen^(60-2*i)*geometric : Nat) : Int)

def squareCoeff (p : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map (fun j => p[j]?.getD 0 * p[i-j]?.getD 0)).sum

def raw : List Int :=
  let p := cellCoefficients
  let sq := (List.range 61).map (squareCoeff p)
  (List.range 63).map fun i =>
    let centre := if i=0 then 0 else sq[i-1]?.getD 0
    let tail := if i<2 then 0 else sq[i-2]?.getD 0
    (if i=0 then ((fieldDen^2*common^2 : Nat) : Int) else 0) -
      ((fieldNum^2 : Nat) : Int)*(sq[i]?.getD 0-centre+tail)

set_option maxRecDepth 16384
set_option maxHeartbeats 80000000

/-- All 63 transformed coefficients are positive for the degree-62 cell
polynomial. The calculation uses natural powers with exponent at most 60. -/
theorem positive : ((transform raw).all (fun c => decide (0<c)))=true := by decide +kernel

/-- Pointwise finite-cell sign certificate at every rational point in the
unit interval after clearing the homogeneous denominator. -/
theorem cell (x y : Int) (hx : 0≤x) (hy : 0≤y) : 0≤value raw x (x+y) := by
  apply certifies raw _ x y hx hy
  intro c hc
  have h := List.all_eq_true.mp positive c hc
  exact Int.le_of_lt (of_decide_eq_true h)

end Erdos41.RmsRationalCell
#print axioms Erdos41.RmsRationalCell.positive
#print axioms Erdos41.RmsRationalCell.cell
