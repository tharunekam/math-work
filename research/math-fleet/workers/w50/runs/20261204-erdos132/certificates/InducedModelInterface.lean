module
public import InducedSearch
public import TargetCatalogue
public section
namespace Erdos132.Coverage.InducedModelInterface
open Catalogue InducedSearch
@[expose] def Final (t : Id) : Prop := t = 5521 ∨ t = 5522 ∨ t = 5523 ∨ t = 5524

@[expose] def At (r t : Id) : Prop :=
  (t ∈ TargetCatalogue.candidates r ↔ ∃ w, Valid 6 9 (by decide) (codes r) (codes t) w) ∧
  (t ∈ TargetCatalogue.candidates r ↔ Maps 6 9 (codes r) (codes t))

@[expose] def Row (r : Id) : Prop := ∀ t : Id, Final t → At r t

@[expose] def Interval (lo hi : Nat) : Prop := ∀ r : Id, lo ≤ r.val → r.val ≤ hi → Row r

theorem present {r t : Id} {w : Nat} (listed : t ∈ TargetCatalogue.candidates r)
    (seen : Valid 6 9 (by decide) (codes r) (codes t) w) :
    At r t :=
  ⟨⟨fun _ => ⟨w,seen⟩,fun _ => listed⟩, ⟨fun _ => maps_of_valid seen,fun _ => listed⟩⟩

theorem absent {r t : Id} (unlisted : t ∉ TargetCatalogue.candidates r)
    (impossible : ¬ Maps 6 9 (codes r) (codes t)) : At r t :=
  ⟨⟨fun h => (unlisted h).elim,fun ⟨_,h⟩ => (impossible (maps_of_valid h)).elim⟩,
    ⟨fun h => (unlisted h).elim,fun h => (impossible h).elim⟩⟩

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
