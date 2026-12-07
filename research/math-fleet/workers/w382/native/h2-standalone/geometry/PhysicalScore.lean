import SupersetPlanes
import ImplicitTwelve

namespace Erdos142Interval90.PhysicalScore
open FourTermInterval FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.SupersetPlanes

/-- Four simultaneous Boolean truth planes store the binary digits of a score. -/
structure Digits where
  one : Nat
  two : Nat
  four : Nat
  eight : Nat

def zero : Digits := ⟨0,0,0,0⟩

def read (p : Digits) (w : Nat) :=
  (if p.one.testBit w then 1 else 0) + 2*((if p.two.testBit w then 1 else 0) +
  2*((if p.four.testBit w then 1 else 0) + 2*(if p.eight.testBit w then 1 else 0)))

private def changeDigit (mark : Nat) (bit : Bool) (previous : Nat) : Nat :=
  if bit then previous ||| mark else previous ^^^ (previous &&& mark)

def write (p : Digits) (mark k : Nat) : Digits :=
  ⟨changeDigit mark (k.testBit 0) p.one,changeDigit mark (k.testBit 1) p.two,
   changeDigit mark (k.testBit 2) p.four,changeDigit mark (k.testBit 3) p.eight⟩

private theorem change_at (mark : Nat) (bit : Bool) (previous w : Nat) :
    (changeDigit mark bit previous).testBit w =
      if mark.testBit w then bit else previous.testBit w := by
  cases bit <;> cases h : mark.testBit w <;> cases q : previous.testBit w <;>
    simp [changeDigit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h,q]

private theorem recover (k : Nat) (small : k < 16) :
    (if k.testBit 0 then 1 else 0) + 2*((if k.testBit 1 then 1 else 0) +
    2*((if k.testBit 2 then 1 else 0) + 2*(if k.testBit 3 then 1 else 0))) = k := by
  have options : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨
      k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 := by omega
  rcases options with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> decide

theorem write_at (p : Digits) (mark k w : Nat) (small : k < 16) :
    read (write p mark k) w = if mark.testBit w then k else read p w := by
  cases h : mark.testBit w
  · simp [read,write,change_at,h]
  · simpa [read,write,change_at,h] using recover k small

/-- In increasing order, each marked rank replaces smaller scores. -/
def build (n : Nat) : Nat → Digits
  | 0 => zero
  | k+1 => write (build n k) (rankPlane n (k+1)) (k+1)

theorem reaches (n m limit k : Nat) (fits : limit < 16) (upto : k ≤ limit)
    (hit : (rankPlane n k).testBit m = true) : k ≤ read (build n limit) m := by
  induction limit with
  | zero => omega
  | succ limit ih =>
    rw [build,write_at _ _ _ _ fits]
    cases yes : (rankPlane n (limit+1)).testBit m
    · have different : k ≠ limit+1 := by
        intro same
        subst k
        exact Bool.noConfusion (hit.symm.trans yes)
      exact ih (by omega) (by omega)
    · exact upto

theorem upper23 (m : Nat) (inside : m < 2^23) :
    Local 23 m (read (build 23 14) m) := by
  intro s free support
  have hi : count s 0 23 ≤ 14 := bound_sound ForwardCap44.all free 0 23 (by decide)
  exact reaches 23 m 14 _ (by decide) hi (rank_contains 23 m _ inside free rfl support)

end Erdos142Interval90.PhysicalScore
