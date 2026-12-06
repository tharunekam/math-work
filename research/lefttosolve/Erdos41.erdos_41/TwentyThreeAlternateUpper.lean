module
prelude
public import DescendingRowAudit
public import GlobalCubicValue

@[expose] public section
namespace Erdos41.TwentyThreeAlternateUpper

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def row : List Nat := [0,6,14,23,47,68,120,252,324,540,725,1865,2685,3367,4190,4661,6051,7132,8534,9899,10831,13176,14845]

theorem attained : GlobalCubicCertificate.Attains row 23 8534 6859 18 := by
  exact ⟨by decide,by decide,DescendingRowAudit.increasing_row _ (by decide +kernel),
    by decide,by decide,by decide⟩

theorem global_upper : FrontierMinimax.numerator 6859 23≤8534 :=
  GlobalCubicValue.upper (by decide) attained

def seed : List Nat := [4190,3367,2685,1865,725,540,324,252,120,68,47,23,14,6,0]
def strictCap (i : Nat) := (8534*i^3-1)/6859

/-- There are only 46 nodes across the entire strict search at this
particular 15-entry prefix. -/
theorem strict_empty : FrontierCandidates.empty strictCap 8 15 seed=true := by decide +kernel

theorem prescribed_optimum :
    GlobalCubicCertificate.Attains row 23 8534 6859 18 ∧ row.take 15=seed.reverse ∧
    ∀P : Nat → Prop,PrefixTransplant.B3 P → PrefixTransplant.Supported P seed →
      ∀xs : List Nat,PrefixTransplant.Supported P xs → xs.length=8 →
        ¬RootedFrontier.Follows strictCap 15 seed xs := by
  refine ⟨attained,by decide,?_⟩
  intro P hp hs xs hx length fit
  exact FrontierCandidates.refutes hp strictCap 8 15 seed xs strict_empty hs hx length fit

end Erdos41.TwentyThreeAlternateUpper
#print axioms Erdos41.TwentyThreeAlternateUpper.attained
#print axioms Erdos41.TwentyThreeAlternateUpper.global_upper
#print axioms Erdos41.TwentyThreeAlternateUpper.prescribed_optimum
