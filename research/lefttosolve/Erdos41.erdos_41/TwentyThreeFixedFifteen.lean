module
prelude
public import GlobalDepthTwentyThreeWitness
public import FrontierCandidates

@[expose] public section
namespace Erdos41.TwentyThreeFixedFifteen

def seed : List Nat := [3860,2638,1757,1340,725,540,324,252,120,68,47,23,14,6,0]
def strictCap (i : Nat) := (9963*i^3-1)/8000

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

/-- The exact one-copy and two-copy search has no eight-step completion
below the strict rational price at the prescribed 15-entry prefix. -/
theorem strict_empty : FrontierCandidates.empty strictCap 8 15 seed=true := by decide +kernel

theorem no_cheaper {P : Nat → Prop} (B3 : PrefixTransplant.B3 P)
    (prefix_ok : PrefixTransplant.Supported P seed)
    (tail : List Nat) (tail_ok : PrefixTransplant.Supported P tail) (length : tail.length=8)
    (cheaper : RootedFrontier.Follows strictCap 15 seed tail) : False :=
  FrontierCandidates.refutes B3 strictCap 8 15 seed tail strict_empty prefix_ok tail_ok length cheaper

/-- The matching attained price belongs to the same prescribed family. -/
theorem optimum :
    GlobalCubicCertificate.Attains GlobalDepthTwentyThreeWitness.row 23 9963 8000 19 ∧
    GlobalDepthTwentyThreeWitness.row.take 15=seed.reverse ∧
    ∀P : Nat → Prop,PrefixTransplant.B3 P → PrefixTransplant.Supported P seed →
      ∀tail : List Nat,PrefixTransplant.Supported P tail → tail.length=8 →
        ¬RootedFrontier.Follows strictCap 15 seed tail :=
  ⟨GlobalDepthTwentyThreeWitness.attained,by decide,fun _ hp hs xs hx n => no_cheaper hp hs xs hx n⟩

end Erdos41.TwentyThreeFixedFifteen
#print axioms Erdos41.TwentyThreeFixedFifteen.strict_empty
#print axioms Erdos41.TwentyThreeFixedFifteen.optimum
