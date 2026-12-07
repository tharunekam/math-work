module
prelude
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import MixedShellB3

@[expose] public section
namespace Erdos41.UnfoldedMixedShellCharge
open MixedShellCharge

/-- The original cardinal-three multiset hypothesis on the same set of natural sites. -/
abbrev Condition (A : Set Nat) : Prop :=
  ∀ I J : Multiset Nat, (∀ x ∈ I, x ∈ A) → (∀ x ∈ J, x ∈ A) →
    I.card = 3 → J.card = 3 → I.sum = J.sum → I = J

theorem unique (A : Set Nat) (B : Condition A) : ListTripleBridge.Unique (fun x => x ∈ A) := by
  intro u v hu hv lu lv se
  exact Multiset.coe_eq_coe.mp (B (u : Multiset Nat) (v : Multiset Nat) hu hv lu lv se)

theorem two (A : Set Nat) (B : Condition A) {σ : Type} (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites (fun x => x ∈ A) rows)
    (land : ∀ r ∈ rows, value r ∈ palette) (tag : EdgeTag rows) :
    rows.length ≤ 2 * palette.length :=
  b3_two (unique A B) rows palette distinct sites land tag

theorem ordered (A : Set Nat) (B : Condition A) {σ : Type} (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites (fun x => x ∈ A) rows)
    (land : ∀ r ∈ rows, value r ∈ palette) (tag : EdgeTag rows)
    (order : ∀ r ∈ rows, r.old ≤ r.high) : rows.length ≤ palette.length :=
  b3_ordered (unique A B) rows palette distinct sites land tag order

theorem separated (A : Set Nat) (B : Condition A) {σ : Type} (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites (fun x => x ∈ A) rows)
    (land : ∀ r ∈ rows, value r ∈ palette)
    (tag : ∀ r ∈ rows, ∀ s ∈ rows, r.neg = s.neg → r.shell = s.shell)
    (roles : ∀ r ∈ rows, ∀ s ∈ rows, r.shell = s.shell → r.old ≠ s.high) :
    rows.length ≤ palette.length :=
  b3_separated (unique A B) rows palette distinct sites land tag roles

end Erdos41.UnfoldedMixedShellCharge
#print axioms Erdos41.UnfoldedMixedShellCharge.two
#print axioms Erdos41.UnfoldedMixedShellCharge.ordered
#print axioms Erdos41.UnfoldedMixedShellCharge.separated
