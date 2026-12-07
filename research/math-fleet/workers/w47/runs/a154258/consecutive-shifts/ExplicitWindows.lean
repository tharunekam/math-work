module
prelude
public import ShiftDigits
public import Init.Data.Array.Lemmas
@[expose] public section

namespace SunA154258.ConsecutiveShifts.Windows
open SunA154258.HardRectangle SunA154258.QuartetCore

structure Witness where
  offset : Nat
  s : Nat
  t : Nat
  deriving Inhabited
def eligible (w : Witness) : Bool :=
  2 ≤ w.s && 2 ≤ w.t && (fastFib w.s % 2 == 1 || fastFib w.t % 2 == 1)
def total (w : Witness) : Nat := w.offset + fastFib w.s + (fastFib w.t)^2
def covers (offsets : List Nat) (a n : Nat) : Prop :=
  ∃ p s t : Nat, (∃ d ∈ offsets, p = a+d) ∧ 2 ≤ s ∧ 2 ≤ t ∧
    (fastFib s % 2 = 1 ∨ fastFib t % 2 = 1) ∧ n = p + fastFib s + (fastFib t)^2

theorem from_witness {offsets : List Nat} {a n : Nat} (w : Witness)
    (hw : eligible w = true) (hd : w.offset ∈ offsets) (ht : total w = n) :
    covers offsets a (a+n) := by
  simp only [eligible, Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq,
    beq_iff_eq] at hw
  have eqn : w.offset + fastFib w.s + (fastFib w.t)^2 = n := ht
  exact ⟨a+w.offset,w.s,w.t,⟨w.offset,hd,rfl⟩,hw.1.1,hw.1.2,hw.2,by omega⟩

private def table17 : Array Witness := #[⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨4,4,2⟩,⟨0,5,3⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨4,5,3⟩,⟨0,5,4⟩,⟨4,3,4⟩,⟨4,4,4⟩,⟨0,6,4⟩,⟨4,5,4⟩]

private theorem check17 : ∀ j : Fin 17,
    let w := table17[j.val]!
    eligible w = true ∧ w.offset ∈ [0,4] ∧ total w = 2+j.val := by decide +kernel

theorem cover17 (a : Nat) (j : Fin 17) : covers [0,4] a (a+(2+j.val)) := by
  obtain ⟨he,hd,ht⟩ := check17 j
  exact from_witness (table17[j.val]!) he hd ht

#print axioms cover17

private def table16 : Array Witness := #[⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,5,3⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,5,4⟩,⟨6,5,3⟩,⟨6,2,4⟩,⟨0,6,4⟩,⟨6,4,4⟩]

private theorem check16 : ∀ j : Fin 16,
    let w := table16[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6] ∧ total w = 3+j.val := by decide +kernel

theorem cover16 (a : Nat) (j : Fin 16) : covers [0,6] a (a+(3+j.val)) := by
  obtain ⟨he,hd,ht⟩ := check16 j
  exact from_witness (table16[j.val]!) he hd ht

#print axioms cover16

private def table46 : Array Witness := #[⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,5,3⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,5,4⟩,⟨6,5,3⟩,⟨6,2,4⟩,⟨0,6,4⟩,⟨6,4,4⟩,⟨12,4,3⟩,⟨6,5,4⟩,⟨12,5,3⟩,⟨0,7,4⟩,⟨6,6,4⟩,⟨12,4,4⟩,⟨0,8,3⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨12,6,4⟩,⟨0,5,5⟩,⟨6,8,3⟩,⟨6,2,5⟩,⟨0,6,5⟩,⟨6,4,5⟩,⟨0,9,2⟩,⟨6,5,5⟩,⟨12,8,3⟩,⟨0,7,5⟩,⟨6,6,5⟩,⟨12,4,5⟩,⟨6,9,2⟩,⟨12,5,5⟩,⟨0,9,4⟩,⟨6,7,5⟩,⟨12,6,5⟩,⟨0,8,5⟩,⟨12,9,2⟩]

private theorem check46 : ∀ j : Fin 46,
    let w := table46[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6,12] ∧ total w = 2+j.val := by decide +kernel

theorem cover46 (a : Nat) (j : Fin 46) : covers [0,6,12] a (a+(2+j.val)) := by
  obtain ⟨he,hd,ht⟩ := check46 j
  exact from_witness (table46[j.val]!) he hd ht

#print axioms cover46

private def table45 : Array Witness := #[⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,5,3⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,5,4⟩,⟨6,5,3⟩,⟨6,2,4⟩,⟨0,6,4⟩,⟨6,4,4⟩,⟨12,4,3⟩,⟨6,5,4⟩,⟨12,5,3⟩,⟨0,7,4⟩,⟨6,6,4⟩,⟨12,4,4⟩,⟨0,8,3⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨12,6,4⟩,⟨0,5,5⟩,⟨6,8,3⟩,⟨6,2,5⟩,⟨0,6,5⟩,⟨6,4,5⟩,⟨0,9,2⟩,⟨6,5,5⟩,⟨12,8,3⟩,⟨0,7,5⟩,⟨6,6,5⟩,⟨12,4,5⟩,⟨6,9,2⟩,⟨12,5,5⟩,⟨0,9,4⟩,⟨6,7,5⟩,⟨12,6,5⟩,⟨0,8,5⟩,⟨12,9,2⟩]

private theorem check45 : ∀ j : Fin 45,
    let w := table45[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6,12] ∧ total w = 3+j.val := by decide +kernel

theorem cover45 (a : Nat) (j : Fin 45) : covers [0,6,12] a (a+(3+j.val)) := by
  obtain ⟨he,hd,ht⟩ := check45 j
  exact from_witness (table45[j.val]!) he hd ht

#print axioms cover45
end SunA154258.ConsecutiveShifts.Windows
