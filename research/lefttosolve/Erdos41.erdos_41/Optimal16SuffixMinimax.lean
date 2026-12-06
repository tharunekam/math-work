module
prelude
public import DepthSixteen395Upper
public import RootedFrontier
public import FrontierBitset

@[expose] public section
namespace Erdos41.Optimal16SuffixMinimax

open PrefixTransplant
abbrev seed := DepthSixteen395Upper.row.reverse

def strict (p q i : Nat) := (p*i^3-1)/q

private def book18 : List (List (List Nat)) := [[[4858,4975,5090,5094]],[[],[],[],[]]]
def row18 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714,5116,5829]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked18 :
    RootedFrontier.run FrontierBitset.blocked (strict 5116 4913) 16 [seed] book18=true := by
  decide +kernel

/-- No 18-point extension of this exact 16-point prefix meets all strict deadlines. -/
theorem lower18 {P : Nat → Prop} (hp : B3 P) (root : Supported P seed)
    (xs : List Nat) (hs : Supported P xs) (length : xs.length=2)
    (fits : RootedFrontier.Follows (strict 5116 4913) 16 seed xs) : False := by
  exact RootedFrontier.refutes FrontierBitset.blocked (FrontierBitset.blocked_excludes hp)
    _ book18 16 [seed] seed xs checked18 (by simp) root hs length fits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem attained18 : row18.take 16 = DepthSixteen395Upper.row ∧ row18.length=18 ∧
    row18.Pairwise (· < ·) ∧ B3 (fun x => x∈row18) ∧
    (row18.zipIdx.all (fun z => decide (4913*z.1 ≤ 5116*(z.2+1)^3)))=true ∧
    (row18.zipIdx.any (fun z => decide (4913*z.1 = 5116*(z.2+1)^3)))=true := by
  refine ⟨by decide, by decide, by decide, SortedTripleMask.b3_of_pass row18 (by decide +kernel), by decide, by decide⟩

#print axioms Erdos41.Optimal16SuffixMinimax.lower18
#print axioms Erdos41.Optimal16SuffixMinimax.attained18

private def book19 : List (List (List Nat)) := [[[4858,4975,5090,5094,5116,5121,5154,5155,5193,5220]],[[6164],[],[],[],[5829,6044],[5908],[5312,5941,6082],[5868],[5906,5980,6121],[6007]],[[],[],[],[],[],[],[],[],[],[],[],[]]]
def row19 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714,4858,6164,7318]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked19 :
    RootedFrontier.run FrontierBitset.blocked (strict 7318 6859) 16 [seed] book19=true := by
  decide +kernel

/-- No 19-point extension of this exact 16-point prefix meets all strict deadlines. -/
theorem lower19 {P : Nat → Prop} (hp : B3 P) (root : Supported P seed)
    (xs : List Nat) (hs : Supported P xs) (length : xs.length=3)
    (fits : RootedFrontier.Follows (strict 7318 6859) 16 seed xs) : False := by
  exact RootedFrontier.refutes FrontierBitset.blocked (FrontierBitset.blocked_excludes hp)
    _ book19 16 [seed] seed xs checked19 (by simp) root hs length fits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem attained19 : row19.take 16 = DepthSixteen395Upper.row ∧ row19.length=19 ∧
    row19.Pairwise (· < ·) ∧ B3 (fun x => x∈row19) ∧
    (row19.zipIdx.all (fun z => decide (6859*z.1 ≤ 7318*(z.2+1)^3)))=true ∧
    (row19.zipIdx.any (fun z => decide (6859*z.1 = 7318*(z.2+1)^3)))=true := by
  refine ⟨by decide, by decide, by decide, SortedTripleMask.b3_of_pass row19 (by decide +kernel), by decide, by decide⟩

#print axioms Erdos41.Optimal16SuffixMinimax.lower19
#print axioms Erdos41.Optimal16SuffixMinimax.attained19

end Erdos41.Optimal16SuffixMinimax
