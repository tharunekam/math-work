module
public import CanonicalScope
public section
namespace Erdos132.Coverage.CanonicalInterval
open Catalogue CanonicalRestriction CanonicalMasks CanonicalTable

@[expose] def Range (P : Id → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i.val → i.val ≤ hi → P i

theorem atom (P : Id → Prop) (k : Nat) (hk : k < 5525) (h : P ⟨k,hk⟩) : Range P k k := by
  intro i lo hi
  have eq : i = ⟨k,hk⟩ := Fin.ext (Nat.le_antisymm hi lo)
  simpa only [eq] using h

theorem combine {P : Id → Prop} {lo mid hi : Nat} (a : Range P lo mid)
    (b : Range P (mid+1) hi) : Range P lo hi := by
  intro i low high
  by_cases h : i.val ≤ mid
  · exact a i low h
  · exact b i (Nat.lt_of_not_ge h) high

@[expose] def Model (i : Id) : Prop := ∀ base row : List Colour,
  Placement (codes i) base row → permits table base row = true

end Erdos132.Coverage.CanonicalInterval
#print axioms Erdos132.Coverage.CanonicalInterval.atom
#print axioms Erdos132.Coverage.CanonicalInterval.combine
