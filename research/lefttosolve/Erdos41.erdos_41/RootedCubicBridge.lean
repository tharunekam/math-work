module

prelude
public import RootedFrontier

@[expose] public section

namespace Erdos41.RootedCubicBridge

/-- Pointwise deadlines and strict increase imply the reversed-prefix
continuation predicate used by the finite search. -/
theorem follows_of_bounds (deadline : Nat → Nat) (depth : Nat) (r xs : List Nat)
    (inc : (r.reverse++xs).Pairwise (· < ·))
    (bounds : ∀ i, i<xs.length → (xs[i]?.getD 0) ≤ deadline (depth+i+1)) :
    RootedFrontier.Follows deadline depth r xs := by
  induction xs generalizing depth r with
  | nil => trivial
  | cons x xs ih =>
    have ordered := List.pairwise_append.mp inc
    refine ⟨?_,by simpa using bounds 0 (by simp),?_⟩
    · intro a ha
      exact ordered.2.2 a (by simpa using ha) x (by simp)
    · apply ih (depth+1) (x::r)
      · simpa [List.reverse_cons,List.append_assoc] using inc
      · intro i hi
        have h := bounds (i+1) (by simpa using hi)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- A strict frontier refutation forces a one-based cubic ratio witness
inside the continuation, for any increasing B₃ row with that fixed prefix. -/
theorem exists_large {p q depth k : Nat} (hq : 0<q) (r xs : List Nat)
    (refuted : ∀ {P : Nat → Prop}, PrefixTransplant.B3 P →
      PrefixTransplant.Supported P r → PrefixTransplant.Supported P xs →
      RootedFrontier.Follows (fun i => (p*i^3-1)/q) depth r xs → False)
    (hlen : xs.length=k) (inc : (r.reverse++xs).Pairwise (· < ·))
    (hb : PrefixTransplant.B3 (fun x => x ∈ r.reverse++xs)) :
    ∃ i : Fin k, p*(depth+i.val+1)^3 ≤ q*(xs[i.val]?.getD 0) := by
  classical
  apply Classical.byContradiction
  intro bad
  apply refuted hb (fun a ha => List.mem_append_left _ (by simpa using ha))
    (fun a ha => List.mem_append_right _ ha)
  apply follows_of_bounds _ _ _ _ inc
  intro i hi
  have hik : i<k := by simpa [← hlen] using hi
  have hlt : q*(xs[i]?.getD 0) < p*(depth+i+1)^3 := Nat.lt_of_not_ge
    (fun he => bad ⟨⟨i,hik⟩,he⟩)
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [Nat.mul_comm]
  omega

end Erdos41.RootedCubicBridge
#print axioms Erdos41.RootedCubicBridge.exists_large
