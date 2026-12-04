
namespace MathFleetNatGroupBank
open scoped BigOperators

/-- Exact automorphism image 1 of the accepted six-guard diagonal cell. -/
def gap760Image1 : Code where
  label
    | Sum.inl i => ![15,0,1,4,2,3,15,15] i
    | Sum.inr i => ![15,15,5,15,15,4,5,15] i
  amount := ![83,57,86,57,98,119,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32780,32776,32769,32771,32768,32800,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

/-- Exact automorphism image 2 of the accepted six-guard diagonal cell. -/
def gap760Image2 : Code where
  label
    | Sum.inl i => ![3,2,4,1,0,15,15,15] i
    | Sum.inr i => ![15,15,5,15,15,4,5,15] i
  amount := ![83,57,86,57,98,119,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32780,32776,32769,32771,32768,32800,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

/-- Exact automorphism image 3 of the accepted six-guard diagonal cell. -/
def gap760Image3 : Code where
  label
    | Sum.inl i => ![3,2,4,1,0,15,15,15] i
    | Sum.inr i => ![15,15,4,15,15,5,15,5] i
  amount := ![83,57,86,57,98,119,0,0,0,0,0,0,0,0,0,0]
  edgeRows := ![32780,32776,32769,32771,32768,32800,32768,32768,32768,32768,32768,32768,32768,32768,32768,65535]

def gap760Images : Fin 4 → Code := ![gap760, gap760Image1, gap760Image2, gap760Image3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem gap760Images_valid (i : Fin 4) : ValidMantel (gap760Images i) := by
  fin_cases i <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem gap760Images_score (i : Fin 4) :
    MathFleetMantelGroups.natMantelScore (relation (gap760Images i))
      (gap760Images i).amount = 74633 := by
  fin_cases i <;> decide

theorem gap760Images_sparse (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (i : Fin 4)
    (hc : ∀ k : K, ((gap760Images i).amount k : ℝ) ≤
      1000*MathFleetCapacityProfiles.groupMass (gap760Images i).label w k) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ (1 : ℝ)/2 ∧
      (1 : ℝ)/2-(∑ v ∈ I, w v) ≤ w j ∧
      25*MathFleetFractionalRounding.Q MathFleetCanonicalVega.graph
        (fun v => if v ∈ I then w v else if v=j then
          (1 : ℝ)/2-(∑ u ∈ I, w u) else 0) ≤ 1 :=
  mantel_code_sparse w hw (gap760Images i) (gap760Images_valid i) hc

end MathFleetNatGroupBank
