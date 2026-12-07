module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedMixedShellCharge

@[expose] public section
namespace Erdos41.OriginalMixedShellCharge
open MixedShellCharge

theorem two (A : Set Nat) (B : NtupleCondition A 3) {σ : Type} (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites (fun x => x ∈ A) rows)
    (land : ∀ r ∈ rows, value r ∈ palette) (tag : EdgeTag rows) :
    rows.length ≤ 2 * palette.length :=
  UnfoldedMixedShellCharge.two A B rows palette distinct sites land tag

theorem ordered (A : Set Nat) (B : NtupleCondition A 3) {σ : Type} (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites (fun x => x ∈ A) rows)
    (land : ∀ r ∈ rows, value r ∈ palette) (tag : EdgeTag rows)
    (order : ∀ r ∈ rows, r.old ≤ r.high) : rows.length ≤ palette.length :=
  UnfoldedMixedShellCharge.ordered A B rows palette distinct sites land tag order

theorem separated (A : Set Nat) (B : NtupleCondition A 3) {σ : Type} (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites (fun x => x ∈ A) rows)
    (land : ∀ r ∈ rows, value r ∈ palette)
    (tag : ∀ r ∈ rows, ∀ s ∈ rows, r.neg = s.neg → r.shell = s.shell)
    (roles : ∀ r ∈ rows, ∀ s ∈ rows, r.shell = s.shell → r.old ≠ s.high) :
    rows.length ≤ palette.length :=
  UnfoldedMixedShellCharge.separated A B rows palette distinct sites land tag roles

end Erdos41.OriginalMixedShellCharge
#print axioms Erdos41.OriginalMixedShellCharge.two
#print axioms Erdos41.OriginalMixedShellCharge.ordered
#print axioms Erdos41.OriginalMixedShellCharge.separated
