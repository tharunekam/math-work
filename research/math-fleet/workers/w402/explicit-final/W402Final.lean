import EightDistances
import ExplicitD2Join
import ExplicitD3Join
import ExplicitD4Join
import ExplicitD5Join
import ExplicitD6Join
import ExplicitDistance7
import ExplicitDistance8
import ExplicitDistance9

/-! The checked bounded graph theorem, with the statement copied from the registered reduction. -/

namespace W402.Final

open SimpleGraph

theorem bounded_two_defects :
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  intro W _ H _ M many cap few floor ordinary
  exact W402.suffice_eight_distances
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance2.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance3.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance4.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance5.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance6.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance7.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance8.complete H)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.LocalDistance9.complete H)
    W H M many cap few floor ordinary

#print axioms bounded_two_defects

end W402.Final
