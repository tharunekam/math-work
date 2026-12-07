module
prelude
public import DepthNineteen6339Upper
public import RootedFrontierPartition
public import FrontierBitset
@[expose] public section
namespace Erdos41.DepthNineteen6339Next
open PrefixTransplant RootedFrontier RootedFrontierPartition
abbrev seed := DepthNineteen6339Upper.row.reverse

private theorem no_children : Dead (fun _ => 9873) 19 1 [seed] := by
  apply step (kids:=[]) FrontierBitset.blocked (fun hp => FrontierBitset.blocked_excludes hp)
  · decide +kernel
  · intro _ _ r hr
    simp at hr

theorem least (P : Nat → Prop) (hp : B3 P) (hrow : Supported P seed) (x : Nat)
    (above : ∀ a∈seed, a<x) (hx : P x) : 9874≤x := by
  rcases Nat.lt_or_ge x 9874 with hl|hh
  · exfalso
    apply no_children hp seed (by simp) hrow [x]
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact hx
    · rfl
    · exact ⟨above,by omega,True.intro⟩
  · exact hh

def row := DepthNineteen6339Upper.row ++ [9874]

theorem attained : row.length=20 ∧ row.Pairwise (· < ·) ∧ B3 (fun x => x∈row) ∧
    row.zipIdx.all (fun z => decide (4000*z.1 ≤ 4937*(z.2+1)^3))=true ∧
    4000*(9874:Nat)=4937*20^3 := by
  exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass row (by decide +kernel),by decide,by decide⟩

end Erdos41.DepthNineteen6339Next
#print axioms Erdos41.DepthNineteen6339Next.least
#print axioms Erdos41.DepthNineteen6339Next.attained
