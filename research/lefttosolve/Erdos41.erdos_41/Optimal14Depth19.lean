module

prelude
public import FrontierCachedSearch
public import RootedCubicBridge
public import Optimal14Depth19Upper

@[expose] public section

namespace Erdos41.Optimal14Depth19

/-- The prescribed depth-fourteen minimizer, stored in chronological order. -/
def «prefix» : List Nat := [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566]

private def deadline (i : Nat) : Nat := (5090*i^3-1)/4913

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000000 in
set_option exponentiation.threshold 32768 in
private theorem exhausted :
    FrontierCachedSearch.run 7107 deadline 5 14 «prefix».reverse = true := by
  decide +kernel

/-- Every increasing nineteen-site B₃ continuation of the prescribed prefix
has a rank at which the site-to-cube ratio is at least 5090/4913. -/
theorem lower (xs : List Nat) (len : xs.length = 5)
    (inc : («prefix» ++ xs).Pairwise (· < ·))
    (uniq : PrefixTransplant.B3 (fun x => x ∈ «prefix» ++ xs)) :
    ∃ i : Fin 5, 5090*(14+i.val+1)^3 ≤ 4913*(xs[i.val]?.getD 0) := by
  have bound : ∀ x ∈ «prefix».reverse, x ≤ 7107 := by
    intro x hx
    simp [«prefix»] at hx
    omega
  have empty := exhausted
  rw [FrontierCachedSearch.run_eq 7107 deadline 5 14 «prefix».reverse bound] at empty
  apply RootedCubicBridge.exists_large (q := 4913) (p := 5090) (depth := 14)
    (by decide) «prefix».reverse xs _ len (by simpa using inc) (by simpa using uniq)
  intro P hP hr hx hf
  exact FrontierCandidates.refutes hP deadline 5 14 «prefix».reverse xs empty hr hx len hf

/-- The witness extends this very prefix, meets every deadline, and has
equality at rank seventeen. Together with `lower` this gives the exact price. -/
theorem attained :
    Optimal14Depth19Upper.row.take 14 = «prefix» ∧
    Optimal14Depth19Upper.row.Pairwise (· < ·) ∧
    PrefixTransplant.B3 (fun x => x ∈ Optimal14Depth19Upper.row) ∧
    Optimal14Depth19Upper.row.length = 19 ∧
    (∀ i : Fin 19, 4913*(Optimal14Depth19Upper.row[i.val]?.getD 0) ≤ 5090*(i.val+1)^3) ∧
    4913*(Optimal14Depth19Upper.row[16]?.getD 0) = 5090*(17:Nat)^3 :=
  ⟨by decide, Optimal14Depth19Upper.increasing.1, Optimal14Depth19Upper.attained⟩

end Erdos41.Optimal14Depth19

#print axioms Erdos41.Optimal14Depth19.lower
#print axioms Erdos41.Optimal14Depth19.attained
