import LocalDistance2
import LocalDistance3
import LocalDistance4
import LocalDistance5
import LocalDistance6
import LocalDistance7
import LocalDistance8
import LocalDistance9
import EightDistances

namespace W402

open SimpleGraph

private theorem directDistance2 : ShortDistanceCase 2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance2.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance3 : ShortDistanceCase 3 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance3.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance4 : ShortDistanceCase 4 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance4.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance5 : ShortDistanceCase 5 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance5.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance6 : ShortDistanceCase 6 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance6.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance7 : ShortDistanceCase 7 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance7.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance8 : ShortDistanceCase 8 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance8.complete G conn distance cap floor ordinary atA atB near

private theorem directDistance9 : ShortDistanceCase 9 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact LocalDistance9.complete G conn distance cap floor ordinary atA atB near

/-- The finite Erdős 64 auxiliary-graph statement on its original vertex type. -/
theorem complete_by_direct_distances (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  suffice_eight_distances directDistance2 directDistance3 directDistance4 directDistance5 directDistance6 directDistance7 directDistance8 directDistance9
    V G M many cap few floor ordinary

end W402
