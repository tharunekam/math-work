module
prelude
public import Optimal14Depth19
public import SortedTripleMask

@[expose] public section
namespace Erdos41.Optimal14Depth20

/-- The last six sites attain the first possible cost at rank twenty for
the fixed fourteen-site prefix. The maximum occurs at rank nineteen. -/
def row : List Nat :=
  [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,2704,4347,4979,6088,7330,8483]

private def deadline (i : Nat) : Nat := (7330*i^3-1)/6859

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
set_option exponentiation.threshold 32768 in
private theorem exhausted :
    FrontierCachedSearch.run 8549 deadline 6 14 Optimal14Depth19.«prefix».reverse = true := by
  decide +kernel

theorem lower (xs : List Nat) (len : xs.length=6)
    (inc : (Optimal14Depth19.«prefix» ++ xs).Pairwise (· < ·))
    (uniq : PrefixTransplant.B3 (fun x => x∈Optimal14Depth19.«prefix» ++ xs)) :
    ∃ i : Fin 6, 7330*(14+i.val+1)^3≤6859*(xs[i.val]?.getD 0) := by
  have bound : ∀x∈Optimal14Depth19.«prefix».reverse,x≤8549 := by
    intro x hx
    simp [Optimal14Depth19.«prefix»] at hx
    omega
  have empty := exhausted
  rw [FrontierCachedSearch.run_eq 8549 deadline 6 14 Optimal14Depth19.«prefix».reverse bound] at empty
  apply RootedCubicBridge.exists_large (q:=6859) (p:=7330) (depth:=14)
    (by decide) Optimal14Depth19.«prefix».reverse xs _ len (by simpa using inc) (by simpa using uniq)
  intro P hP hr hx hf
  exact FrontierCandidates.refutes hP deadline 6 14 Optimal14Depth19.«prefix».reverse xs empty hr hx len hf

private theorem checked : (SortedTripleMask.run 0
    ((SortedTripleMask.triples row).map List.sum)).isSome=true := by decide +kernel

theorem attained :
    row.take 14=Optimal14Depth19.«prefix» ∧ row.Pairwise (· < ·) ∧
    PrefixTransplant.B3 (fun x => x∈row) ∧ row.length=20 ∧
    (∀i : Fin 20,6859*(row[i.val]?.getD 0)≤7330*(i.val+1)^3) ∧
    6859*(row[18]?.getD 0)=7330*(19:Nat)^3 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass row checked,by decide,by decide,by decide⟩

end Erdos41.Optimal14Depth20
#print axioms Erdos41.Optimal14Depth20.lower
#print axioms Erdos41.Optimal14Depth20.attained
