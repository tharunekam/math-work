import BipartiteShort

namespace Erdos77HornClosure

open Erdos77BipartiteShort

variable {V : Type*}

def RuleClosed (R : Finset V → V → Prop) (S : V → Prop) : Prop :=
  ∀ A v, R A v → (∀ u ∈ A, S u) → S v

/-- The least closed predicate, defined as an intersection of models. -/
def Forced (R : Finset V → V → Prop) (v : V) : Prop :=
  ∀ S : V → Prop, RuleClosed R S → S v

theorem forced_closed (R : Finset V → V → Prop) :
    RuleClosed R (Forced R) := by
  intro A v hR hA S hS
  exact hS A v hR (fun u hu => hA u hu S hS)

/-- Exact feasibility of Horn rules with negative clauses. -/
theorem horn_feasible_iff (R : Finset V → V → Prop) (Bad : Finset V → Prop) :
    (∃ S : V → Prop, RuleClosed R S ∧
      (∀ A, Bad A → ¬ (∀ u ∈ A, S u))) ↔
    (∀ A, Bad A → ¬ (∀ u ∈ A, Forced R u)) := by
  constructor
  · rintro ⟨S, hS, hBad⟩ A hA hF
    exact hBad A hA (fun u hu => hF u hu S hS)
  · intro h
    exact ⟨Forced R, forced_closed R, h⟩

/-- Without an empty-premise rule or empty negative clause, the empty
predicate satisfies the Horn system. -/
theorem empty_model (R : Finset V → V → Prop) (Bad : Finset V → Prop)
    (hR : ∀ A v, R A v → A.Nonempty)
    (hB : ∀ A, Bad A → A.Nonempty) :
    RuleClosed R (fun _ => False) ∧
      (∀ A, Bad A → ¬ (∀ u ∈ A, False)) := by
  constructor
  · intro A v h hv
    obtain ⟨u, hu⟩ := hR A v h
    exact hv u hu
  · intro A h hv
    obtain ⟨u, hu⟩ := hB A h
    exact hv u hu

theorem phase_same {a c x : Bool} (h : a = c) :
    phasePaint a x = c ↔ x = true := by
  subst c
  cases a <;> cases x <;> simp [phasePaint]

theorem phase_different {a c x : Bool} (h : a ≠ c) :
    phasePaint a x = c ↔ x = false := by
  cases a <;> cases c <;> cases x <;> simp_all [phasePaint]

/-- Every monochromatic rectangle prohibition becomes an implication
from all equal-phase variables to at least one opposite-phase variable. -/
theorem phase_rectangle_iff (a x : V → Bool) (K : Finset V) (c : Bool) :
    (¬ (∀ p ∈ K, phasePaint (a p) (x p) = c)) ↔
      ((∀ p ∈ K, a p = c → x p = true) →
        ∃ p ∈ K, a p ≠ c ∧ x p = true) := by
  classical
  constructor
  · intro hs hp
    by_contra hn
    apply hs
    intro p hpk
    by_cases ha : a p = c
    · exact (phase_same ha).mpr (hp p hpk ha)
    · have hx : x p = false := by
        cases hh : x p with
        | false => rfl
        | true => exact (hn ⟨p, hpk, ha, hh⟩).elim
      exact (phase_different ha).mpr hx
  · intro hs hm
    have hp : ∀ p ∈ K, a p = c → x p = true := by
      intro p hpk ha
      exact (phase_same ha).mp (hm p hpk)
    obtain ⟨p, hpk, ha, ht⟩ := hs hp
    have hf := (phase_different ha).mp (hm p hpk)
    rw [ht] at hf
    contradiction

/-- A valid pairwise Horn phase makes the complement paint avoid
every rectangle of cardinality at least two. -/
theorem pair_phase_gate [DecidableEq V] (a : V → Bool) (K : Finset V) (c : Bool)
    (hcard : 2 ≤ K.card)
    (hpair : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → a p = c ∨ a q = c) :
    ¬ (∀ p ∈ K, phasePaint (a p) false = c) := by
  intro hm
  have hn : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hn
  have hn' : (K.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp]
    omega)
  obtain ⟨q, hq⟩ := hn'
  have hq' := Finset.mem_erase.mp hq
  rcases hpair p hp q hq'.2 hq'.1.symm with ha | ha
  · have h := (phase_same ha).mp (hm p hp)
    contradiction
  · have h := (phase_same ha).mp (hm q hq'.2)
    contradiction

end Erdos77HornClosure

#print axioms Erdos77HornClosure.forced_closed
#print axioms Erdos77HornClosure.horn_feasible_iff
#print axioms Erdos77HornClosure.empty_model
#print axioms Erdos77HornClosure.phase_same
#print axioms Erdos77HornClosure.phase_different
#print axioms Erdos77HornClosure.phase_rectangle_iff
#print axioms Erdos77HornClosure.pair_phase_gate
