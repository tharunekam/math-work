module
public import CoverageCatalogue
public import CoverageRooted
public section

namespace Erdos132.Coverage.Early
open Erdos132.Coverage.Catalogue

@[expose] def numbered (n : Nat) : Id := ⟨n % 5525, Nat.mod_lt _ (by decide)⟩

theorem numbered_val (i : Id) : numbered i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[expose] def Between (p : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i

theorem single {p : Nat → Prop} {i : Nat} (h : p i) : Between p i (i+1) := by
  intro j lo hi
  have eq : j = i := by omega
  exact eq.symm ▸ h

theorem split {p : Nat → Prop} {a b c : Nat} (left : Between p a b)
    (right : Between p b c) : Between p a c := by
  intro i lo hi
  by_cases h : i < b
  · exact left i lo h
  · exact right i (Nat.le_of_not_gt h) hi

theorem block (p : Nat → Prop) [DecidablePred p] (start size : Nat)
    (cert : (List.range size).all (fun j => decide (p (start+j))) = true) :
    Between p start (start+size) := by
  intro i lo hi
  have contained : i-start < size := by omega
  have valid := (List.all_eq_true.mp cert) (i-start) (List.mem_range.mpr contained)
  have add : start+(i-start) = i := by omega
  rw [add] at valid
  exact of_decide_eq_true valid

end Erdos132.Coverage.Early

#print axioms Erdos132.Coverage.Early.single
#print axioms Erdos132.Coverage.Early.split
#print axioms Erdos132.Coverage.Early.block
