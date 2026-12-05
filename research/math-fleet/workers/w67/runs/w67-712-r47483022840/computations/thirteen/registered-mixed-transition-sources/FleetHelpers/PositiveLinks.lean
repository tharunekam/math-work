import FleetHelpers.PairClassificationCohort
import FleetHelpers.WordRelabelCorpus

namespace FleetHelpers.PositiveLinks

open FleetHelpers.PairClassificationCohort FleetHelpers.WordRelabelCorpus

def SupportsOne (p : Parent) (targets : List Nat) (trace : List Entry) : Prop :=
  ∀ a ∈ p.listed, ∃ r ∈ trace, r.base = p.mask ∧ r.link = a ∧
    targets[r.childId]? = some r.target

def Supports (parents : List Parent) (targets : List Nat) (trace : List Entry) : Prop :=
  ∀ p ∈ parents, SupportsOne p targets trace

def matchesAt (base a : Nat) (targets : List Nat) (trace : List Entry) (i : Nat) : Bool :=
  match trace[i]? with
  | none => false
  | some r => decide (r.base = base ∧ r.link = a ∧ targets[r.childId]? = some r.target)

def lookupCheck (base : Nat) (targets : List Nat) (trace : List Entry) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: rest, i :: tail => matchesAt base a targets trace i && lookupCheck base targets trace rest tail
  | _, _ => false

theorem lookup_sound (base : Nat) (targets : List Nat) (trace : List Entry) (links indices : List Nat)
    (h : lookupCheck base targets trace links indices = true) :
    ∀ a ∈ links, ∃ r ∈ trace, r.base = base ∧ r.link = a ∧ targets[r.childId]? = some r.target := by
  induction links generalizing indices with
  | nil => simp
  | cons a links ih =>
    cases indices with
    | nil => simp [lookupCheck] at h
    | cons i ids =>
      have eqs := Bool.and_eq_true_iff.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · cases hit : trace[i]? with
        | none => simp [matchesAt,hit] at eqs
        | some r =>
          exact ⟨r,List.mem_of_getElem? hit,by simpa [matchesAt,hit] using eqs.1⟩
      · exact ih ids eqs.2 x later

theorem empty {p : Parent} {targets : List Nat} {trace : List Entry} (h : p.listed = []) :
    SupportsOne p targets trace := by
  intro a ha
  rw [h] at ha
  exact (List.not_mem_nil ha).elim

theorem nil (targets : List Nat) (trace : List Entry) : Supports [] targets trace := by
  intro p h
  exact (List.not_mem_nil h).elim

theorem cons {p : Parent} {ps : List Parent} {targets : List Nat} {trace : List Entry}
    (h : SupportsOne p targets trace) (rest : Supports ps targets trace) :
    Supports (p::ps) targets trace := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact rest q hq

theorem join {ps qs : List Parent} {targets : List Nat} {trace : List Entry}
    (l : Supports ps targets trace) (r : Supports qs targets trace) :
    Supports (ps++qs) targets trace := by
  intro p hp
  exact (List.mem_append.mp hp).elim (l p) (r p)

#print axioms lookup_sound
end FleetHelpers.PositiveLinks
