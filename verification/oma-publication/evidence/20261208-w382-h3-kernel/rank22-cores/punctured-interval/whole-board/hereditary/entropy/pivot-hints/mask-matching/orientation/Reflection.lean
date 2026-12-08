module
prelude
public import Lean
public section

namespace OMA.Erdos142.Omission
def leftSites (w : Nat) : List Nat := (List.range 45).filter (fun j => w.testBit j)
end OMA.Erdos142.Omission

namespace OMA.Erdos142P23Suffix
namespace FourTermInterval
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False
def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]
end FourTermInterval

namespace FourTermInterval.Extrema
def mask (s : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if s i then 1 else 0) + 2 * mask s (i+1) n

theorem mask_testBit (s : Nat → Bool) (i n j : Nat) (hj : j < n) :
    (mask s i n).testBit j = s (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      cases e : s i <;> simp [mask, e, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, mask]
      have eq : ((if s i = true then 1 else 0) + 2 * mask s (i+1) n)/2 = mask s (i+1) n := by
        split <;> omega
      rw [eq, ih (i+1) j (by omega)]
      congr 1
      omega
end FourTermInterval.Extrema

namespace Erdos142Interval90.PhysicalDecision
def Known (s : Nat → Bool) (word : Nat) := ∀ i, word.testBit i = true → i < 90 ∧ s i = true
end Erdos142Interval90.PhysicalDecision

namespace FourTermInterval

/-- Reflect the first 45 sites. The padded selection stays progression-free
on the entire interval, so the original left-word classifier applies. -/
def halfMirror (s : Nat → Bool) (i : Nat) : Bool :=
  if i < 45 then s (44-i) else false

theorem halfMirror_free {s : Nat → Bool} (free : Free s 90) : Free (halfMirror s) 90 := by
  intro a d positive room h0 h1 h2 h3
  have pull (j : Nat) (chosen : halfMirror s j = true) : j < 45 ∧ s (44-j) = true := by
    by_cases inside : j < 45
    · exact ⟨inside, by simpa only [halfMirror, if_pos inside] using chosen⟩
    · simp [halfMirror, inside] at chosen
  have endInside := (pull _ h3).1
  have e0 : 44-(a+3*d)+3*d = 44-a := by omega
  have e1 : 44-(a+3*d)+2*d = 44-(a+d) := by omega
  have e2 : 44-(a+3*d)+d = 44-(a+2*d) := by omega
  exact free (44-(a+3*d)) d positive (by omega) (pull _ h3).2
    (by simpa only [e2] using (pull _ h2).2)
    (by simpa only [e1] using (pull _ h1).2)
    (by simpa only [e0] using (pull _ h0).2)

theorem halfMirror_count (s : Nat → Bool) (i n : Nat) (within : i+n ≤ 45) :
    count (halfMirror s) i n = count s (45-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 45-(i+1)-n = 45-i-(n+1) := by omega
    have last : 45-i-(n+1)+n = 44-i := by omega
    have append : count s (45-i-(n+1)) (n+1) =
        count s (45-i-(n+1)) n + (if s (44-i) then 1 else 0) := by
      rw [count_append, last]
      simp only [count, Nat.add_zero]
    have current : halfMirror s i = s (44-i) := by
      simp only [halfMirror, if_pos (show i < 45 by omega)]
    rw [count, rest, base, append, current]
    exact Nat.add_comm _ _

/-- The two 23-site end intervals cover the whole 45-site support. -/
theorem otherEnd_has_twelve {s : Nat → Bool} (left : count s 0 45 = 23)
    (low : ¬ 12 ≤ count s 22 23) : 12 ≤ count s 0 23 := by
  have whole := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at whole
  have first := count_append s 0 22 1
  change count s 0 23 = count s 0 22 + count s 22 1 at first
  omega

theorem rank_orientation {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) :
    12 ≤ count s 22 23 ∨
      (Free (halfMirror s) 90 ∧ count (halfMirror s) 0 45 = 23 ∧
        12 ≤ count (halfMirror s) 22 23) := by
  by_cases high : 12 ≤ count s 22 23
  · exact Or.inl high
  · right
    have full : count (halfMirror s) 0 45 = count s 0 45 := halfMirror_count s 0 45 (by decide)
    have tail : count (halfMirror s) 22 23 = count s 0 23 := halfMirror_count s 22 23 (by decide)
    refine ⟨halfMirror_free free, full.trans left, ?_⟩
    rw [tail]
    exact otherEnd_has_twelve left high

end FourTermInterval

namespace Erdos142Interval90.WholeRight23
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision

def reverseWord (w : Nat) : Nat := mask (fun j => w.testBit (44-j)) 0 45

theorem reflected_sites {s : Nat → Bool} {w : Nat} (held : Known (halfMirror s) w) :
    ∀ j ∈ _root_.OMA.Erdos142.Omission.leftSites (reverseWord w), s j = true := by
  intro j member
  have part := List.mem_filter.mp member
  have inside : j < 45 := List.mem_range.mp part.1
  have bit : w.testBit (44-j) = true := by
    have physical := mask_testBit (fun k => w.testBit (44-k)) 0 45 j inside
    calc
      w.testBit (44-j) = (reverseWord w).testBit j := by
        simpa only [reverseWord, Nat.zero_add] using physical.symm
      _ = true := part.2
  have same : 44-(44-j) = j := by omega
  have other : 44-j < 45 := by omega
  simpa only [halfMirror, if_pos other, same] using (held (44-j) bit).2

end Erdos142Interval90.WholeRight23

end OMA.Erdos142P23Suffix

#print axioms OMA.Erdos142P23Suffix.FourTermInterval.halfMirror_free
#print axioms OMA.Erdos142P23Suffix.FourTermInterval.halfMirror_count
#print axioms OMA.Erdos142P23Suffix.FourTermInterval.otherEnd_has_twelve
#print axioms OMA.Erdos142P23Suffix.FourTermInterval.rank_orientation
#print axioms OMA.Erdos142P23Suffix.Erdos142Interval90.WholeRight23.reflected_sites
