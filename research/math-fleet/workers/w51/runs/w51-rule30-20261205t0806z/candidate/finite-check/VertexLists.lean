import Std

/-! Ordinary-kernel checks for vertex labels in a bounded graph certificate. -/

namespace W402.VertexLists

/-- Inspect each vertex once, rejecting repeated or out-of-range names. -/
def boundedFresh (limit : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | seen, x :: xs =>
    decide (x < limit) && decide (seen.testBit x = false) &&
      boundedFresh limit (seen ||| 2^x) xs

private theorem free_insert (seen x y : Nat) :
    (seen ||| 2^x).testBit y = false ↔ seen.testBit y = false ∧ x ≠ y := by
  by_cases h : x = y <;> simp [Nat.testBit_two_pow, h]

theorem boundedFresh_spec (limit seen : Nat) (xs : List Nat) :
    boundedFresh limit seen xs = true ↔
      xs.Nodup ∧ (∀ x ∈ xs, x < limit) ∧ (∀ x ∈ xs, seen.testBit x = false) := by
  induction xs generalizing seen with
  | nil => simp [boundedFresh]
  | cons x xs ih =>
    simp only [boundedFresh, Bool.and_eq_true, decide_eq_true_eq, ih,
      List.nodup_cons, List.forall_mem_cons, free_insert]
    constructor
    · rintro ⟨⟨inside, unused⟩, distinct, bounded, fresh⟩
      refine ⟨⟨?_, distinct⟩, ⟨inside, bounded⟩, ⟨unused, ?_⟩⟩
      · intro member
        exact (fresh x member).2 rfl
      · intro y member
        exact (fresh y member).1
    · rintro ⟨⟨absent, distinct⟩, ⟨inside, bounded⟩, ⟨unused, fresh⟩⟩
      refine ⟨⟨inside, unused⟩, distinct, bounded, ?_⟩
      intro y member
      refine ⟨fresh y member, ?_⟩
      rintro rfl
      exact absent member

theorem boundedFresh_eq (limit : Nat) (xs : List Nat) :
    boundedFresh limit 0 xs = (decide xs.Nodup && xs.all (fun x => decide (x < limit))) := by
  apply Bool.eq_iff_iff.mpr
  change boundedFresh limit 0 xs = true ↔ _ = true
  simp [boundedFresh_spec]

/-- Pack one label per base-32 digit. -/
def pack : List Nat → Nat
  | [] => 0
  | x :: xs => x % 32 + 32 * pack xs

def digit (packed index : Nat) : Nat := (packed / 32^index) % 32

private theorem digit_tail (x i : Nat) (xs : List Nat) :
    digit (pack (x :: xs)) (i+1) = digit (pack xs) i := by
  have small : x % 32 < 32 := Nat.mod_lt _ (by decide)
  have remove : pack (x :: xs) / 32 = pack xs := by
    simp only [pack, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
      Nat.div_eq_of_lt small, Nat.zero_add]
  change (pack (x :: xs) / 32^(i+1)) % 32 = (pack xs / 32^i) % 32
  rw [Nat.pow_succ, Nat.mul_comm (32^i) 32, ← Nat.div_div_eq_div_mul, remove]

/-- This equality includes an arbitrary out-of-range index, where the label defaults to zero. -/
theorem digit_pack (xs : List Nat) (i : Nat) :
    digit (pack xs) i = (xs[i]?.getD 0) % 32 := by
  induction xs generalizing i with
  | nil => simp [pack, digit]
  | cons x xs ih =>
    cases i with
    | zero => simp [pack, digit]
    | succ i => simpa only [digit_tail, List.getElem?_cons_succ] using ih i

theorem digit_at (xs : List Nat) (i : Nat) (inside : i < xs.length)
    (bounded : ∀ x ∈ xs, x < 32) :
    digit (pack xs) i = xs[i] := by
  have entry : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
  rw [digit_pack, entry, Option.getD_some, Nat.mod_eq_of_lt (bounded _ (List.getElem_mem inside))]

#print axioms boundedFresh_spec
#print axioms boundedFresh_eq
#print axioms digit_pack
#print axioms digit_at

end W402.VertexLists
