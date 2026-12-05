module
public import CoverageCore
public import TargetCatalogue
public section
namespace Erdos132.Coverage.InducedModelInterface
open Catalogue
@[expose] def Final (t : Id) : Prop := t = 5521 ∨ t = 5522 ∨ t = 5523 ∨ t = 5524

@[expose] def Row (r : Id) : Prop := ∀ t : Id, Final t →
    (t ∈ TargetCatalogue.candidates r ↔ ∃ w, Valid 6 9 (by decide) (codes r) (codes t) w)

@[expose] def Interval (lo hi : Nat) : Prop := ∀ r : Id, lo ≤ r.val → r.val ≤ hi → Row r

theorem present {r t : Id} {w : Nat} (listed : t ∈ TargetCatalogue.candidates r)
    (seen : Valid 6 9 (by decide) (codes r) (codes t) w) :
    t ∈ TargetCatalogue.candidates r ↔ ∃ v, Valid 6 9 (by decide) (codes r) (codes t) v :=
  ⟨fun _ => ⟨w,seen⟩,fun _ => listed⟩

theorem absent {r t : Id} (unlisted : t ∉ TargetCatalogue.candidates r)
    (impossible : ∀ w, ¬ Valid 6 9 (by decide) (codes r) (codes t) w) :
    t ∈ TargetCatalogue.candidates r ↔ ∃ v, Valid 6 9 (by decide) (codes r) (codes t) v :=
  ⟨fun h => (unlisted h).elim,fun ⟨v,h⟩ => (impossible v h).elim⟩

theorem single (r : Id) (row : Row r) : Interval r.val r.val := by
  intro j hlo hhi
  have eq : j = r := Fin.ext (Nat.le_antisymm hhi hlo)
  subst j
  exact row

theorem join {lo mid hi : Nat} (left : Interval lo mid) (right : Interval (mid+1) hi) :
    Interval lo hi := by
  intro r hlo hhi
  by_cases bound : r.val ≤ mid
  · exact left r hlo bound
  · exact right r (by omega) hhi

end Erdos132.Coverage.InducedModelInterface
#print axioms Erdos132.Coverage.InducedModelInterface.single
#print axioms Erdos132.Coverage.InducedModelInterface.join
