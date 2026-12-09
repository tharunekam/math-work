module
prelude
public import Repeated41ForestIntervals
import Init.Data.List.Lemmas
public import Init.Data.Nat.Dvd
import Init.RCases

@[expose] public section
namespace Repeated41ForestSplit

def core10 : List Nat := [3,5,7,13,127,3301,163,1303,3361,8191]

def ordinaryGroups (g7 g163 g3361 g8191 : Bool) : List Nat :=
  (if g7 then [7,13,127,3301] else []) ++ (if g163 then [163,1303] else []) ++
  (if g3361 then [3361] else []) ++ (if g8191 then [8191] else [])

/-- The ten known primes have four freely allocated groups. All primality and
unitary-balance information needed here is the ordinary-edge rule and the fact
that five belongs to the binary forest. -/
theorem four_groups (side : Nat → Bool) (five : side 5 = true)
    (edge : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → side p = side q) :
    let g7 := side 7
    let g163 := side 163
    let g3361 := side 3361
    let g8191 := side 8191
    core10.filter side = [3,5]++ordinaryGroups g7 g163 g3361 g8191 ∧
      core10.filter (fun p => !(side p)) = ordinaryGroups (!g7) (!g163) (!g3361) (!g8191) := by
  have eq3 := (edge 5 (by decide) 3 (by decide) (by decide)).symm.trans five
  have eq13 := edge 13 (by decide) 7 (by decide) (by decide)
  have eq3301 := (edge 3301 (by decide) 13 (by decide) (by decide)).trans eq13
  have eq127 := (edge 3301 (by decide) 127 (by decide) (by decide)).symm.trans eq3301
  have eq1303 := edge 1303 (by decide) 163 (by decide) (by decide)
  cases h7 : side 7 <;> cases h163 : side 163 <;> cases h3361 : side 3361 <;> cases h8191 : side 8191 <;>
    simp [core10,ordinaryGroups,eq3,five,eq13,eq3301,eq127,eq1303,h7,h163,h3361,h8191]

/-- Every known-side decomposition persists when the unknown ordinary primes
are restored in their original order. -/
theorem known_side_perm {P K R : List Nat} (h : P.Perm (K++R)) (side : Nat → Bool) :
    (P.filter side).Perm ((K.filter side)++(R.filter side)) := by
  simpa only [List.filter_append] using h.filter (p := side)

end Repeated41ForestSplit
