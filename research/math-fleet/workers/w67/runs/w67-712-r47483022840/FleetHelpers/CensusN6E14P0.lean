import FleetHelpers.DegreeCertificate

namespace FleetHelpers.CensusN6E14P0
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

def oldVertices : Nat := 5
def baseMask : Nat := 254
def required : Nat := 7
def targetEdges : Nat := 14
def model : LinkCase :=
  ⟨10,3,[[0,2,5],[0,3,6],[1,2,7],[1,3,8],[2,3,9],[4,5,7],[4,6,8]],[995]⟩
def cuts : List DegreeCut :=
  [⟨[0,1,2,3],2⟩,⟨[0,4,5,6],3⟩,⟨[1,4,7,8],3⟩,⟨[2,5,7,9],3⟩,⟨[3,6,8,9],3⟩]

private def weights : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, w => (w % 64,(w / 64) % 4) :: weights n (w / 256)

private def t0 := Certificate.leaf (weights 9 3000037108842603447941)
private def cx0 : List Row := input model cuts
private theorem v0 : check cx0 t0 = true := by decide +kernel

theorem reject (x : List Int) (h : Holds (input model cuts) x) : False := sound t0 v0 h

theorem classify (m : Nat) (count : (present model.size m).length = required)
    (hit : ∀ q ∈ model.clauses, ∃ i ∈ q, i < model.size ∧ m.testBit i = false)
    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount model.size m d.star) :
    ∃ a ∈ model.listed, present model.size a = present model.size m := by
  apply DegreeCertificate.forced_link model cuts m reject
  · rw [count]
    decide
  · rw [count]
    decide
  · exact hit
  · exact degrees

#print axioms classify
end FleetHelpers.CensusN6E14P0
