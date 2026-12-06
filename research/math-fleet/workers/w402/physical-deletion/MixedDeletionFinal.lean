import DeletionEightDistances
import DeletionD2Join
import ExplicitD3Join
import ExplicitD4Join
import ExplicitD5Join
import ExplicitD6Join
import ExplicitDistance7
import ExplicitDistance8
import DeletionDistance9

/-! The original registered theorem, using a vertex-inductive distance-two case. -/

namespace W402.DeletionFinal

open SimpleGraph

theorem bounded_two_defects :
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  intro W _ H _ M many cap few floor ordinary
  exact W402.suffice_eight_deletion_cases
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.DeletionDistance2.complete H)
    (fun _ _ H _ _ _ conn dist cap minimum rest atA atB near _ _ =>
      Erdos64BoundedCycles.LocalDistance3.complete H conn dist cap minimum rest atA atB near)
    (fun _ _ H _ _ _ conn dist cap minimum rest atA atB near _ _ =>
      Erdos64BoundedCycles.LocalDistance4.complete H conn dist cap minimum rest atA atB near)
    (fun _ _ H _ _ _ conn dist cap minimum rest atA atB near _ _ =>
      Erdos64BoundedCycles.LocalDistance5.complete H conn dist cap minimum rest atA atB near)
    (fun _ _ H _ _ _ conn dist cap minimum rest atA atB near _ _ =>
      Erdos64BoundedCycles.LocalDistance6.complete H conn dist cap minimum rest atA atB near)
    (fun _ _ H _ _ _ conn dist cap minimum rest atA atB near _ _ =>
      Erdos64BoundedCycles.LocalDistance7.complete H conn dist cap minimum rest atA atB near)
    (fun _ _ H _ _ _ conn dist cap minimum rest atA atB near _ _ =>
      Erdos64BoundedCycles.LocalDistance8.complete H conn dist cap minimum rest atA atB near)
    (fun _ _ H _ _ _ => Erdos64BoundedCycles.DeletionDistance9.complete H)
    W H M many cap few floor ordinary

#print axioms bounded_two_defects

end W402.DeletionFinal
