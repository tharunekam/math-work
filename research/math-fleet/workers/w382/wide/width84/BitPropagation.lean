import Sparse33Logic

namespace Erdos142Interval90.BitPropagation
open Erdos142Interval90.SparseMidpoint

/-- The four summands correspond to the four possible positions of a missing site. -/
def obstruction (w d : Nat) : Nat :=
  (((w >>> d) &&& (w >>> (2*d))) &&& (w >>> (3*d))) |||
  ((((w <<< d) &&& (w >>> d)) &&& (w >>> (2*d))) |||
  ((((w <<< (2*d)) &&& (w <<< d)) &&& (w >>> d)) |||
    (((w <<< (3*d)) &&& (w <<< (2*d))) &&& (w <<< d))))

theorem obstruction_absent {s : Nat → Bool} {n w j d : Nat}
    (free : Free s n) (known : Known s n w) (within : j < n) (positive : 0 < d)
    (blocked : (obstruction w d).testBit j = true) : s j = false := by
  apply Bool.eq_false_iff.mpr
  intro chosen
  have right (k : Nat) : (w >>> k).testBit j = w.testBit (j+k) := by
    simp [Nat.testBit_shiftRight, Nat.add_comm]
  simp only [obstruction, Nat.testBit_or, Nat.testBit_and, right, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at blocked
  rcases blocked with ⟨⟨b,c⟩,e⟩ | ⟨⟨⟨fit,a⟩,c⟩,e⟩ |
    ⟨⟨⟨fit,a⟩,⟨_,b⟩⟩,e⟩ | ⟨⟨⟨fit,a⟩,⟨_,b⟩⟩,⟨_,c⟩⟩
  · exact free j d positive (known _ e).1 chosen (known _ b).2 (known _ c).2 (known _ e).2
  · obtain ⟨bound,last⟩ := known _ e
    apply free (j-d) d positive (by omega) (known _ a).2
    · rwa [show j-d+d=j by omega]
    · rw [show j-d+2*d=j+d by omega]
      exact (known _ c).2
    · rwa [show j-d+3*d=j+2*d by omega]
  · obtain ⟨bound,last⟩ := known _ e
    apply free (j-2*d) d positive (by omega) (known _ a).2
    · rw [show j-2*d+d=j-d by omega]
      exact (known _ b).2
    · rwa [show j-2*d+2*d=j by omega]
    · rwa [show j-2*d+3*d=j+d by omega]
  · apply free (j-3*d) d positive (by omega) (known _ a).2
    · rw [show j-3*d+d=j-2*d by omega]
      exact (known _ b).2
    · rw [show j-3*d+2*d=j-d by omega]
      exact (known _ c).2
    · rwa [show j-3*d+3*d=j by omega]

def forbidden (w : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => obstruction w d ||| forbidden w ds

theorem forbidden_absent {s : Nat → Bool} {n w j : Nat} (free : Free s n)
    (known : Known s n w) (inside : j < n) (ds : List Nat)
    (positive : ∀ d ∈ ds, 0 < d) (hit : (forbidden w ds).testBit j = true) :
    s j = false := by
  induction ds with
  | nil => simp [forbidden] at hit
  | cons d ds ih =>
    rw [forbidden, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with first | rest
    · exact obstruction_absent free known inside (positive d (by simp)) first
    · exact ih (fun t h => positive t (List.mem_cons_of_mem _ h)) rest

def erase (pool blocked : Nat) : Nat := pool ^^^ (pool &&& blocked)

def Supports (s : Nat → Bool) (board pool : Nat) : Prop :=
  ∀ j < board, s j = true → pool.testBit j = true

theorem retain {s : Nat → Bool} {n pool blocked : Nat} (supported : Supports s n pool)
    (absence : ∀ j < n, blocked.testBit j = true → s j = false) :
    Supports s n (erase pool blocked) := by
  intro j inside on
  have off : blocked.testBit j = false :=
    Bool.eq_false_iff.mpr (fun h => Bool.noConfusion ((absence j inside h).symm.trans on))
  simp [erase, Nat.testBit_xor, Nat.testBit_and, supported j inside on, off]

theorem propagate {s : Nat → Bool} {n pool w : Nat} (free : Free s n) (known : Known s n w)
    (supported : Supports s n pool) (steps : List Nat) (positive : ∀ d ∈ steps, 0 < d) :
    Supports s n (erase pool (forbidden w steps)) :=
  retain supported (fun _ inside => forbidden_absent free known inside steps positive)

theorem remove_unchosen {s : Nat → Bool} {n pool j : Nat} (supported : Supports s n pool)
    (off : s j = false) : Supports s n (erase pool (2^j)) := by
  apply retain supported
  intro i _ hit
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hit
  simpa [hit] using off

end Erdos142Interval90.BitPropagation
