/- SPDX-License-Identifier: Apache-2.0 -/
import W19SubdivisionChain

/-!
For an ordinal Ramsey application, the order in which the construction
visits the rows need not be the desired order of the branches in the
host. A separate assignment of branch labels to ordered cells encodes
the desired order before the finite extensions are made.
-/
namespace W97OrderedBranches
open W19SubdivisionChain

universe u v
variable {I : Type u} {V : Type v}

/-- This also works for strict orders supplied by a caller on subtypes. -/
structure IndependentCopy (before : I → I → Prop) (ltV adj : V → V → Prop)
    (f : I → V) : Prop where
  injective : Function.Injective f
  order : ∀ i j, ltV (f i) (f j) ↔ before i j
  independent : ∀ i j, ¬ adj (f i) (f j)

/-- Select the branch belonging to each prescribed cell. Its order comes
from separation of those cells, independently of the enumeration by ℕ. -/
theorem copy_of_ordered_cells
    (before : I → I → Prop) (ltV adj : V → V → Prop)
    (cell : I → V → Prop) (slot : I → Nat) (slots : Function.Injective slot)
    (separate : ∀ i j x y, i ≠ j → cell i x → cell j y → (ltV x y ↔ before i j))
    (irI : ∀ i, ¬ before i i) (irV : ∀ x, ¬ ltV x x)
    (P : Vertex → V → Prop)
    (assigned : ∀ i x, P (branch (slot i)) x → cell i x)
    {f : Vertex → V} (h : Induced adj P f) :
    IndependentCopy before ltV adj (fun i => f (branch (slot i))) := by
  constructor
  · intro i j e
    exact slots (congrArg Sigma.fst (h.injective e))
  · intro i j
    by_cases e : i = j
    · subst j
      exact ⟨fun h' => (irV _ h').elim, fun h' => (irI _ h').elim⟩
    · exact separate i j _ _ e (assigned i _ (h.vertex _)) (assigned j _ (h.vertex _))
  · intro i j edge
    exact (h.adjacency _ _).mp edge

/-- A negative coloring has a finite stage at which this particular
ordered subdivision construction cannot add its next complete row.
The assertion produces one such stage; it places no bound on the
heights of the other finite stages. -/
theorem finite_trap_of_no_copy
    (before : I → I → Prop) (ltV adj : V → V → Prop)
    (cell : I → V → Prop) (slot : I → Nat) (slots : Function.Injective slot)
    (separate : ∀ i j x y, i ≠ j → cell i x → cell j y → (ltV x y ↔ before i j))
    (irI : ∀ i, ¬ before i i) (irV : ∀ x, ¬ ltV x x)
    (P : Vertex → V → Prop)
    (assigned : ∀ i x, P (branch (slot i)) x → cell i x)
    (noCopy : ¬ ∃ f : I → V, IndependentCopy before ltV adj f) :
    ∃ (n : Nat) (f : StageVertex n → V), Good adj P f ∧
      ¬ ∃ g : StageVertex (n+1) → V, Good adj P g ∧ ∀ p, g (includeOld p) = f p := by
  classical
  apply Classical.byContradiction
  intro allExtend
  have base : ∃ f : StageVertex 0 → V, Good adj P f := by
    refine ⟨fun p => p.1.elim0, ?_, ?_, ?_⟩
    · intro p
      exact p.1.elim0
    · intro p
      exact p.1.elim0
    · intro p
      exact p.1.elim0
  have step (n : Nat) (f : StageVertex n → V) (good : Good adj P f) :
      ∃ g : StageVertex (n+1) → V, Good adj P g ∧ ∀ p, g (includeOld p) = f p := by
    exact Classical.byContradiction (fun h => allExtend ⟨n, f, good, h⟩)
  obtain ⟨f, good⟩ := induced_of_viable_extensions adj P (fun _ f => Good adj P f)
    (fun _ _ h => h) base step
  exact noCopy ⟨_, copy_of_ordered_cells before ltV adj cell slot slots separate
    irI irV P assigned good⟩

#print axioms copy_of_ordered_cells
#print axioms finite_trap_of_no_copy
end W97OrderedBranches
