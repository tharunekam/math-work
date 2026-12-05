module

prelude
public import FrontierInsertionIff

@[expose] public section

namespace Erdos41.FrontierRowCheck

/-- Each successive entry is strictly greater than all entries already seen.
The internal row keeps the most recent entry first. -/
def Grows (row : List Nat) : List Nat → Prop
  | [] => True
  | x::xs => (∀ a∈row, a<x) ∧ Grows (x::row) xs

/-- Inspect the two collision bits before inserting each new entry. -/
def pass (row : List Nat) : List Nat → Bool
  | [] => true
  | x::xs =>
    let t := FrontierExactBitset.twiceMask row
    !(FrontierBitset.rightShiftUnion t row).testBit x && !(t.testBit (2*x)) && pass (x::row) xs

private theorem restrict {P Q : Nat → Prop} (hp : PrefixTransplant.B3 P) (h : ∀ a,Q a→P a) :
    PrefixTransplant.B3 Q := by
  intro l r hl hr ls rs eq
  exact hp l r (fun a ha => h a (hl a ha)) (fun a ha => h a (hr a ha)) ls rs eq

/-- The incremental bit checker decides B₃ exactly on increasing extensions
of any nonempty B₃ seed. -/
theorem pass_iff (row xs : List Nat) (s : Nat) (hs : s∈row) (hp : PrefixTransplant.B3 (fun a => a∈row))
    (grows : Grows row xs) : pass row xs=true ↔ PrefixTransplant.B3 (fun a => a∈xs.reverse++row) := by
  induction xs generalizing row with
  | nil => simpa [pass] using (show True ↔ PrefixTransplant.B3 (fun a => a∈row) from ⟨fun _ => hp,fun _ => trivial⟩)
  | cons x xs ih =>
    obtain ⟨above,next⟩ := grows
    have step := FrontierInsertionIff.insert_iff row x s hs hp above
    have hmem : s∈x::row := List.mem_cons_of_mem _ hs
    have shape : (x::xs).reverse++row=xs.reverse++(x::row) := by simp [List.reverse_cons,List.append_assoc]
    rw [shape]
    change ((!((FrontierBitset.blocked row).testBit x) && !((FrontierExactBitset.twiceMask row).testBit (2*x))) &&
      pass (x::row) xs)=true ↔ _
    simp only [Bool.and_eq_true_iff,Bool.not_eq_true']
    constructor
    · rintro ⟨bits,tail⟩
      exact (ih (x::row) hmem (step.mpr bits) next).mp tail
    · intro whole
      have first : PrefixTransplant.B3 (fun a => a∈x::row) :=
        restrict whole (fun _ h => List.mem_append_right _ h)
      exact ⟨step.mp first,(ih (x::row) hmem first next).mpr whole⟩

/-- The same decision procedure starts with any singleton. -/
theorem from_singleton (s : Nat) (xs : List Nat) (g : Grows [s] xs) :
    pass [s] xs=true ↔ PrefixTransplant.B3 (fun a => a∈s::xs) := by
  have seed : PrefixTransplant.B3 (fun a => a∈[s]) := by
    intro l r hl hr hls hrs _
    have a : l=List.replicate 3 s := List.eq_replicate_iff.mpr
      ⟨hls,fun z hz => by simpa using hl z hz⟩
    have b : r=List.replicate 3 s := List.eq_replicate_iff.mpr
      ⟨hrs,fun z hz => by simpa using hr z hz⟩
    rw [a,b]
  simpa [List.mem_append,or_comm] using pass_iff [s] xs s (by simp) seed g

end Erdos41.FrontierRowCheck
#print axioms Erdos41.FrontierRowCheck.pass_iff
#print axioms Erdos41.FrontierRowCheck.from_singleton
