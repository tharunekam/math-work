import OrientedEars2
import EarDistance2Mask0
import EarDistance2Mask1
import OrientedEars3
import EarDistance3Mask0
import EarDistance3Mask1
import EarDistance3Mask2
import EarDistance3Mask5
import OrientedEars4
import EarDistance4Mask0
import EarDistance4Mask1
import EarDistance4Mask2
import EarDistance4Mask5
import EarDistance4Mask9
import OrientedEars5
import EarDistance5Mask0
import EarDistance5Mask1
import EarDistance5Mask2
import EarDistance5Mask4
import EarDistance5Mask5
import EarDistance5Mask9
import EarDistance5Mask10
import EarDistance5Mask17
import EarDistance5Mask21
import LocalDistance6
import LocalDistance7
import LocalDistance8
import LocalDistance9

namespace W402

open SimpleGraph

private theorem distance2 : ShortDistanceCase 2 := by
  apply OrientedEars2.suffice
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance2Mask0.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance2Mask1.complete G distance cap floor ordinary atA atB near seed

private theorem distance3 : ShortDistanceCase 3 := by
  apply OrientedEars3.suffice
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance3Mask0.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance3Mask1.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance3Mask2.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance3Mask5.complete G distance cap floor ordinary atA atB near seed

private theorem distance4 : ShortDistanceCase 4 := by
  apply OrientedEars4.suffice
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance4Mask0.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance4Mask1.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance4Mask2.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance4Mask5.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance4Mask9.complete G distance cap floor ordinary atA atB near seed

private theorem distance5 : ShortDistanceCase 5 := by
  apply OrientedEars5.suffice
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask0.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask1.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask2.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask4.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask5.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask9.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask10.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask17.complete G distance cap floor ordinary atA atB near seed
  · intro V _ G _ a b distance cap floor ordinary atA atB near seed
    exact EarDistance5Mask21.complete G distance cap floor ordinary atA atB near seed

private theorem distance6 : ShortDistanceCase 6 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance6.complete G conn distance cap floor ordinary atA atB near

private theorem distance7 : ShortDistanceCase 7 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance7.complete G conn distance cap floor ordinary atA atB near

private theorem distance8 : ShortDistanceCase 8 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance8.complete G conn distance cap floor ordinary atA atB near

private theorem distance9 : ShortDistanceCase 9 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance9.complete G conn distance cap floor ordinary atA atB near

/-- The finite Erdős 64 auxiliary-graph statement on its original vertex type. -/
theorem complete_two_defects (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  suffice_eight_distances distance2 distance3 distance4 distance5 distance6 distance7 distance8 distance9
    V G M many cap few floor ordinary

end W402
