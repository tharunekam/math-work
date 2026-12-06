import BoundedDistances
import Order18Distance2
import Order18Distance3
import Order18Distance4
import Order18Distance5
import Order18Distance6
import Order18Distance7
import Order18Distance8
import Order18Distance9

namespace W402.BoundedOrder18

open SimpleGraph

theorem complete :
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 18 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  intro W _ H _ M many cap few floor ordinary
  exact W402.suffice_eight_distances_bounded 18 (by decide)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance2.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance3.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance4.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance5.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance6.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance7.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance8.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.Order18Distance9.complete H)
    W H M many cap few floor ordinary

#print axioms complete

end W402.BoundedOrder18
