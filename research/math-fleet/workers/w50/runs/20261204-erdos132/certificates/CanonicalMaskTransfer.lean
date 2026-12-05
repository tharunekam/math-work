module
public import CanonicalMasks
public import CoverageRows
public section
namespace Erdos132.Coverage.CanonicalMaskTransfer
open CanonicalRestriction CanonicalMasks

private theorem packed_values (n : Nat) (f : Fin n → Colour) :
    pack ((List.ofFn f).map Fin.val) = encodeRow n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.ofFn_succ, List.map_cons, pack, encodeRow] using
      congrArg (fun k => (f 0).val + 4*k) (ih (fun i => f i.succ))

@[expose] def back (q : Colour → Colour) (row : Nat) : Nat :=
  encodeRow 5 (fun i => q (digit row i.val))

theorem back_normal (p q : Colour → Colour) (left : ∀ c, q (p c) = c)
    (f : Fin 5 → Colour) : back q (encodeRow 5 (p ∘ f)) = encodeRow 5 f := by
  apply congrArg (encodeRow 5)
  funext i
  rw [digit_encodeRow]
  exact left (f i)

/-- Checking only the positive normalized list proves the needed raw-row bit or list membership.
The base-specific table value and the inverse palette are established by closed decisions. -/
theorem raw_of_permitted (table : Lookup) (base : List Colour) (normal : List Nat)
    (p q : Colour → Colour) (outcome : Nat → Bool)
    (names : ∀ c, (alphabet [] base).idxOf c = (p c).val)
    (left : ∀ c, q (p c) = c)
    (lookup : table (key base []).1 = some normal)
    (verified : normal.all (fun y => outcome (back q y)) = true)
    (f : Fin 5 → Colour) (permitted : permits table base (List.ofFn f) = true) :
    outcome (encodeRow 5 f) = true := by
  have fn : (alphabet [] base).idxOf = fun c => (p c).val := funext names
  have norm : (key base (List.ofFn f)).2 = encodeRow 5 (p ∘ f) := by
    simp only [key, fn]
    rw [← packed_values]
    simp only [List.map_ofFn, Function.comp_def]
  have head : (key base (List.ofFn f)).1 = (key base []).1 := rfl
  have member : encodeRow 5 (p ∘ f) ∈ normal := by
    simpa only [permits, head, lookup, norm, decide_eq_true_eq] using permitted
  have actual := List.all_eq_true.mp verified _ member
  simpa only [back_normal p q left f] using actual

end Erdos132.Coverage.CanonicalMaskTransfer
#print axioms Erdos132.Coverage.CanonicalMaskTransfer.raw_of_permitted
