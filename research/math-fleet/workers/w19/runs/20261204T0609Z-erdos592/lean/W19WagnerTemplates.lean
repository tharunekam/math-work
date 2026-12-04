/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation

namespace W19WagnerTemplates

/-- The undirected pair with the specified endpoints. -/
def pair (a b i j : Fin 8) : Prop := (i=a ∧ j=b) ∨ (i=b ∧ j=a)

instance (a b i j : Fin 8) : Decidable (pair a b i j) := inferInstanceAs (Decidable (_ ∨ _))

private def adj (p q : Bool) (i j : Fin 8) : Prop :=
  (SimpleGraph.cycleGraph 8).Adj i j ∨ pair 0 4 i j ∨ pair 2 6 i j ∨
    (p=true ∧ pair 1 5 i j) ∨ (q=true ∧ pair 3 7 i j)

private instance (p q : Bool) (i j : Fin 8) : Decidable (adj p q i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- An eight-cycle with both mandatory diameters and the selected optional diameters. -/
def model (p q : Bool) : SimpleGraph (Fin 8) where
  Adj := adj p q
  symm := by
    have h : ∀ p q : Bool,∀ i j : Fin 8, adj p q i j → adj p q j i := by decide
    exact ⟨h p q⟩
  loopless := ⟨by
    have h : ∀ p q : Bool,∀ i : Fin 8,¬adj p q i i := by decide
    exact h p q⟩

instance (p q : Bool) : DecidableRel (model p q).Adj := fun i j => inferInstanceAs (Decidable (adj p q i j))

theorem model_adj (p q : Bool) (i j : Fin 8) :
    (model p q).Adj i j ↔ (SimpleGraph.cycleGraph 8).Adj i j ∨ pair 0 4 i j ∨ pair 2 6 i j ∨
      (p=true ∧ pair 1 5 i j) ∨ (q=true ∧ pair 3 7 i j) := Iff.rfl

/-- The Wagner graph on the cyclic group of order eight: steps ±1 and 4. -/
def wagner : SimpleGraph (Fin 8) where
  Adj i j := (SimpleGraph.cycleGraph 8).Adj i j ∨ i-j=4
  symm := by
    have h : ∀ i j : Fin 8,((SimpleGraph.cycleGraph 8).Adj i j ∨ i-j=4) →
      ((SimpleGraph.cycleGraph 8).Adj j i ∨ j-i=4) := by decide
    exact ⟨h⟩
  loopless := ⟨by
    have h : ∀ i : Fin 8,¬((SimpleGraph.cycleGraph 8).Adj i i ∨ i-i=4) := by decide
    exact h⟩

instance : DecidableRel wagner.Adj := fun i j =>
  inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 8).Adj i j ∨ i-j=4))

theorem full : model true true=wagner := by
  apply SimpleGraph.ext
  have h : ∀ i j : Fin 8, (model true true).Adj i j ↔ wagner.Adj i j := by decide
  exact funext fun i => funext fun j => propext (h i j)

def without15 : Fin 6 → Fin 8 := ![0,4,5,6,2,1]
def without37 : Fin 6 → Fin 8 := ![0,4,3,2,6,7]

/-- This cyclically ordered image induces a six-cycle regardless of the other chord. -/
def embed15 (q : Bool) : (SimpleGraph.cycleGraph 6) ↪g model false q where
  toFun := without15
  inj' := by
    have h : ∀ i j : Fin 6,without15 i=without15 j → i=j := by decide
    exact fun {i j} => h i j
  map_rel_iff' := by
    have h : ∀ q : Bool, ∀ i j : Fin 6,
      (model false q).Adj (without15 i) (without15 j) ↔ (SimpleGraph.cycleGraph 6).Adj i j := by decide
    exact fun {i j} => h q i j

def embed37 (p : Bool) : (SimpleGraph.cycleGraph 6) ↪g model p false where
  toFun := without37
  inj' := by
    have h : ∀ i j : Fin 6,without37 i=without37 j → i=j := by decide
    exact fun {i j} => h i j
  map_rel_iff' := by
    have h : ∀ p : Bool, ∀ i j : Fin 6,
      (model p false).Adj (without37 i) (without37 j) ↔ (SimpleGraph.cycleGraph 6).Adj i j := by decide
    exact fun {i j} => h p i j

theorem classify (p q : Bool) :
    Nonempty ((SimpleGraph.cycleGraph 6) ↪g model p q) ∨ model p q=wagner := by
  cases p with
  | false => exact Or.inl ⟨embed15 q⟩
  | true =>
    cases q with
    | false => exact Or.inl ⟨embed37 true⟩
    | true => exact Or.inr full

theorem transfer {V : Type*} {G : SimpleGraph V} {p q : Bool} (e : model p q ↪g G) :
    Nonempty ((SimpleGraph.cycleGraph 6) ↪g G) ∨ Nonempty (wagner ↪g G) := by
  rcases classify p q with someCycle | eq
  · obtain ⟨cycle⟩ := someCycle
    exact Or.inl ⟨e.comp cycle⟩
  · exact Or.inr ⟨eq ▸ e⟩

/-- Applying the classification inside a specified host subset preserves containment. -/
theorem transfer_in {V : Type*} {G : SimpleGraph V} {S : Set V} {p q : Bool}
    (e : model p q ↪g G) (inside : Set.range e⊆S) :
    (∃ c : (SimpleGraph.cycleGraph 6) ↪g G,Set.range c⊆S) ∨
      (∃ w : wagner ↪g G,Set.range w⊆S) := by
  rcases classify p q with c | eq
  · obtain ⟨c⟩ := c
    exact Or.inl ⟨e.comp c,fun _ ⟨i,hi⟩ => inside ⟨c i,hi⟩⟩
  · have host : ∃ w : model p q ↪g G,Set.range w⊆S := ⟨e,inside⟩
    rw [eq] at host
    exact Or.inr host

end W19WagnerTemplates
