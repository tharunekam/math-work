module
prelude
public import RmsRationalCell

@[expose] public section
namespace Erdos41.RmsRationalDirections
open HomogeneousSign RmsRationalCell

/-- Coefficients of 8^30 Q_30(z/2), in increasing powers of z. -/
def coefficients : List Int := [1237940039285380274899124224,309485009821345068724781056,116056878683004400771792896,48357032784585166988247040,21156201843256010557358080,9520290829465204750811136,4363466630171552177455104,2025895221151077796675584,949638384914567717191680,448440348431879199784960,213009165505142619897856,101663465354727159496704,48713743815806763925504,23420069142214790348800,11291819050710702489600,5457712541176839536640,2643579512132531650560,1282913586770199183360,623638549124402380800,303613504178985369600,148011583287255367680,72243748985446072320,35300922799706603520,17266755717247795200,8453515819902566400,4142222751752257536,2031282310955433984,996832985931833344,489516198448668160,240538131996328320,118264581564861424]

/-- Horner substitution of 1 - t^2 for z in the direction polynomial. -/
def substitute : List Int → List Int
  | [] => []
  | c::cs =>
      let tail := substitute cs
      plus [c] (plus tail (0::0::tail.map Int.neg))

def direction : List Int := substitute coefficients

def atDegree (p : List Int) (i : Nat) : Int := p[i]?.getD 0

def charge : List Int := (List.range 63).map fun i =>
  let shifted := if i<2 then 0 else atDegree direction (i-2)
  ((2^30 : Nat) : Int)*(atDegree direction i+shifted) - (if i≤1 then 8^30 else 0)

def evenCell : List Int := (List.range 61).map fun i =>
  if i%2=0 then atDegree cellCoefficients (i/2) else 0

def signalCoefficients : List Int :=
  let lower := (List.range 125).map (squareCoeff charge)
  let upper := (List.range 121).map (squareCoeff evenCell)
  let leftScale : Int := ((fieldDen*common)^2 : Nat)
  let rightScale : Int := (2*(2^30)^2*fieldNum^2*8^60 : Nat)
  (List.range 127).map fun i =>
    leftScale*atDegree lower i -
      rightScale*(atDegree upper i + (if i<6 then 0 else atDegree upper (i-6)))

def diskCoefficients : List Int :=
  let square := (List.range 61).map (squareCoeff coefficients)
  (List.range 62).map fun i =>
    (if i=0 then 2*8^60 else 0)-2*atDegree square i+
      (if i=0 then 0 else atDegree square (i-1))

set_option maxRecDepth 32768
set_option maxHeartbeats 160000000

theorem disk_signs : (diskCoefficients.all (fun z => decide (0≤z)))=true := by decide +kernel

theorem signal_signs : ((transform signalCoefficients).all (fun z => decide (0<z)))=true := by
  decide +kernel

theorem signal (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    0≤value signalCoefficients x (x+y) := by
  apply certifies signalCoefficients _ x y hx hy
  intro c hc
  exact Int.le_of_lt (of_decide_eq_true (List.all_eq_true.mp signal_signs c hc))

end Erdos41.RmsRationalDirections
#print axioms Erdos41.RmsRationalDirections.disk_signs
#print axioms Erdos41.RmsRationalDirections.signal_signs
#print axioms Erdos41.RmsRationalDirections.signal
