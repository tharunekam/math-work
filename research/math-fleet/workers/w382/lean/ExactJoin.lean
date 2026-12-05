import ParityJoin
import TruthSelections

namespace Erdos142Interval90.ExactJoin

open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns
open Erdos142Interval90.ParityJoin

/-- Cutting to either parity preserves progression-freeness whenever the
reindexed interval lies in the original interval. -/
theorem restrict_free {s : Nat → Bool} {w n p : Nat} (free : Free s n)
    (room : ∀ j < w, 2*j+p < n) : Free (fun j => s (2*j+p)) w := by
  intro a d hd last h0 h1 h2 h3
  have high := room _ last
  apply free (2*a+p) (2*d) (by omega) (by omega) h0
  · simpa only [show 2*a+p+2*d = 2*(a+d)+p by omega] using h1
  · simpa only [show 2*a+p+2*(2*d) = 2*(a+2*d)+p by omega] using h2
  · simpa only [show 2*a+p+3*(2*d) = 2*(a+3*d)+p by omega] using h3

def clipped (w j : Nat) := if j < w then column w j else 0

private theorem known_of_mask {v : Nat → Bool} {w m : Nat} (eq : mask v 0 w = m)
    {j : Nat} (selected : m.testBit j = true) : v j = true := by
  by_cases small : j < w
  · have same := mask_testBit v 0 w j small
    simpa only [eq, Nat.zero_add, selected] using same.symm
  · have monotone : 2^w ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have tooSmall := Nat.lt_of_lt_of_le (mask_bounded v 0 w) monotone
    rw [← eq, Nat.testBit_lt_two_pow tooSmall] at selected
    contradiction

private theorem column_known (v : Nat → Bool) (w j : Nat)
    (b : (clipped w j).testBit (mask v 0 w) = true) : v j = true := by
  by_cases small : j < w
  · simpa only [clipped, if_pos small, column_agrees v w j small] using b
  · simp [clipped, small] at b

/-- The original four-term step appears in the two fixed-side and two
moving-side coordinates of a mixed row. The arithmetic validator discards
any out-of-range row or a row with the wrong parity. -/
def makeRow (p a d : Nat) : Row :=
  let firstFixed := a%2 == p
  let f := if firstFixed then a else a+d
  let g := if firstFixed then a+d else a
  ⟨f/2, (f+2*d)/2, g/2, (g+2*d)/2, a, d, firstFixed⟩

def mixedRows (n p : Nat) : List Row :=
  ((List.range n).flatMap (fun a => (List.range n).map (makeRow p a))).filter (legal n p)

def joined (n p movingWidth fixed k : Nat) : Nat :=
  survivors (validMasks movingWidth k) fixed (clipped movingWidth) (mixedRows n p)

/-- A set with the specified parity populations is represented at its actual
moving-side mask in the computed table. -/
theorem represents {n p fixedWidth movingWidth m k : Nat} {s : Nat → Bool}
    (free : Free s n) (room : ∀ j < movingWidth, 2*j+(1-p) < n)
    (fixed : mask (fun j => s (2*j+p)) 0 fixedWidth = m)
    (size : count (fun j => s (2*j+(1-p))) 0 movingWidth = k) :
    (joined n p movingWidth m k).testBit (mask (fun j => s (2*j+(1-p))) 0 movingWidth) = true := by
  apply keeps_free free (valid_member (restrict_free free room) size)
    (clipped movingWidth) (mixedRows n p)
  · exact fun _ h => (List.mem_filter.mp h).2
  · exact fun _ h => known_of_mask fixed h
  · exact column_known _ movingWidth

theorem unique_if_singleton {n p fw mw m k q : Nat} {s : Nat → Bool}
    (free : Free s n) (room : ∀ j < mw, 2*j+(1-p) < n)
    (fixed : mask (fun j => s (2*j+p)) 0 fw = m)
    (size : count (fun j => s (2*j+(1-p))) 0 mw = k)
    (singleton : joined n p mw m k = 2^q) :
    mask (fun j => s (2*j+(1-p))) 0 mw = q := by
  have present := represents free room fixed size
  rw [singleton, Nat.testBit_two_pow] at present
  exact (of_decide_eq_true present).symm

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Among all 4,194,304 odd-side choices, exactly one eleven-point mask can
accompany this twelve-point even mask in the 45-position interval. -/
theorem unique_45_case {s : Nat → Bool} (free : Free s 45)
    (fixed : mask (fun j => s (2*j)) 0 23 = 5999941)
    (size : count (fun j => s (2*j+1)) 0 22 = 11) :
    mask (fun j => s (2*j+1)) 0 22 = 689079 :=
  unique_if_singleton (p := 0) free (by intro j hj; omega) fixed size (by decide +kernel)

private def exampleBits (i : Nat) := (19575393196603 : Nat).testBit i

theorem realizes_unique_45_case : ∃ s : Nat → Bool, Free s 45 ∧
    mask (fun j => s (2*j)) 0 23 = 5999941 ∧ count (fun j => s (2*j+1)) 0 22 = 11 ∧
    mask (fun j => s (2*j+1)) 0 22 = 689079 := by
  refine ⟨exampleBits, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have checked : ∀ a : Fin 45, ∀ d : Fin 15, 0 < d.val → a.val + 3*d.val < 45 →
      ¬ (exampleBits a.val = true ∧ exampleBits (a.val+d.val) = true ∧
        exampleBits (a.val+2*d.val) = true ∧ exampleBits (a.val+3*d.val) = true) := by decide +kernel
  intro a d hd hl h0 h1 h2 h3
  exact checked ⟨a, by omega⟩ ⟨d, by omega⟩ hd hl ⟨h0,h1,h2,h3⟩

#print axioms realizes_unique_45_case
#print axioms represents
#print axioms unique_45_case

end Erdos142Interval90.ExactJoin
