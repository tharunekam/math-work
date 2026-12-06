import EightDistances
import PairedDistance6
import PairedDistance7
import PairedDistance8
import PairedNine

namespace W402

open SimpleGraph

/-- The four remaining marked distances suffice for the exact bounded dyadic-cycle statement. -/
theorem close_four_marked_distances
    (two : ShortDistanceCase 2) (three : ShortDistanceCase 3)
    (four : ShortDistanceCase 4) (five : ShortDistanceCase 5) :
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  intro V _ G _ M many cap few floor ordinary
  apply suffice_eight_distances two three four five ?_ ?_ ?_ ?_ V G M many cap few floor ordinary
  all_goals intro X _ H _ a b connected distance bound minimum other atA atB near
  · exact Erdos64BoundedCycles.LocalDistance6.complete H connected distance bound minimum other atA atB near
  · exact Erdos64BoundedCycles.LocalDistance7.complete H connected distance bound minimum other atA atB near
  · exact Erdos64BoundedCycles.LocalDistance8.complete H connected distance bound minimum other atA atB near
  · exact Erdos64BoundedCycles.LocalDistance9.complete H connected distance bound minimum other atA atB near

#print axioms close_four_marked_distances

end W402
