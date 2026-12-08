import Lean.Elab.Tactic.Omega

namespace RamseyRank

/-- Sizes of a clique and an independent set with no edges between them. -/
theorem odd_fiber_bound (k independent clique : Nat) (hk : 2 ≤ k)
    (hi : independent < k) (hc : clique < k)
    (hm : 0 < clique → independent + 1 < k) :
    independent + clique ≤ 2 * k - 3 := by
  by_cases h : clique = 0
  · omega
  · have h' := hm (by omega)
    omega

/-- Finite multiplicity inequality for the four cosets over an isotropic subspace.
The counts correspond to the coset representatives 0, c, a and a+c. -/
theorem even_fiber_bound (k z c u v : Nat) (hk : 3 ≤ k)
    (hz : z + c < k) (hu : u < k) (hv : v < k)
    (hcu : 0 < c → u + 1 < k) (hcv : 0 < c → v + 1 < k)
    (hzuv : 0 < u → 0 < v → z + 2 < k) :
    z + c + u + v ≤ 3 * k - 5 := by
  by_cases hc : c = 0
  · by_cases hu' : u = 0
    · omega
    · by_cases hv' : v = 0
      · omega
      · have h := hzuv (by omega) (by omega)
        omega
  · have hu' := hcu (by omega)
    have hv' := hcv (by omega)
    omega

def spreadSize (m : Nat) : Nat := if m = 0 then 1 else 2 ^ m + 1

def orderCap (k r : Nat) : Nat :=
  if r = 0 then k - 1
  else if r % 2 = 1 then (2 * k - 3) * spreadSize ((r - 1) / 2)
  else max ((k - 1) * spreadSize (r / 2))
           ((3 * k - 5) * spreadSize ((r - 2) / 2))

/-- Strict rank exclusions from successive published diagonal Ramsey lower bounds. -/
def checkLowerBounds (k : Nat) : List Nat → Bool
  | [] => true
  | lower :: rest =>
    decide (orderCap k (k - 3) < lower - 1) && checkLowerBounds (k + 1) rest

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem small_rank_exclusions :
    checkLowerBounds 3 [6, 18, 43, 102, 205, 282, 565, 798, 1597, 1640, 2557,
      2989, 5485, 5605, 8917, 11005, 17885, 21725, 30925, 39109, 49421, 49421] = true := by
  decide

end RamseyRank
