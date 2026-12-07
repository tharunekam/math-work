import ProtectedThinning

namespace Erdos142Interval90.ReflectedExterior
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SparseMidpoint (Known)
open Erdos142Interval90.InteriorCapacity (sum_blocks)
open Erdos142Interval90.ExteriorPartition (Excluded)

def reverseBoard (f : Nat → Bool) (i : Nat) : Bool := f (89-i)
def reverseMask (w : Nat) : Nat := mask (reverseBoard w.testBit) 0 90

private theorem mask_limit (f : Nat → Bool) (a m : Nat) : mask f a m < 2^m := by
  induction m generalizing a with
  | zero => decide
  | succ m ih =>
    have tail := ih (a+1)
    rw [mask, Nat.pow_succ]
    split <;> omega

private theorem decoded {w j : Nat} (on : (reverseMask w).testBit j = true) :
    j < 90 ∧ w.testBit (89-j) = true := by
  have fits : j < 90 := by
    by_contra h
    have low := Nat.lt_of_lt_of_le (mask_limit (reverseBoard w.testBit) 0 90)
      (Nat.pow_le_pow_right Nat.zero_lt_two (show 90 ≤ j by omega))
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow low).symm.trans on)
  refine ⟨fits, ?_⟩
  simpa [reverseMask,mask_testBit _ 0 90 j fits,reverseBoard] using on

theorem reflected_free {s : Nat → Bool} (free : Free s 90) : Free (reverseBoard s) 90 := by
  intro i d pos within a b c e
  change s (89-i) = true at a
  change s (89-(i+d)) = true at b
  change s (89-(i+2*d)) = true at c
  change s (89-(i+3*d)) = true at e
  apply free (89-(i+3*d)) d pos (by omega) e
  · rwa [show 89-(i+3*d)+d=89-(i+2*d) by omega]
  · rwa [show 89-(i+3*d)+2*d=89-(i+d) by omega]
  · rwa [show 89-(i+3*d)+3*d=89-i by omega]

private theorem first (s : Nat → Bool) (a m : Nat) :
    count s a (m+1) = (if s a then 1 else 0) + count s (a+1) m := by
  cases h : s a <;> simp [count,h] <;> omega

private theorem last (s : Nat → Bool) (a m : Nat) :
    count s a (m+1) = count s a m + (if s (a+m) then 1 else 0) := by
  have h := sum_blocks s a m 1
  cases on : s (a+m) <;> simpa [count,on] using h

theorem reflected_count (s : Nat → Bool) (a m : Nat) (fits : a+m ≤ 90) :
    count (reverseBoard s) a m = count s (90-(a+m)) m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have next := ih (a := a+1) (by omega)
    have origin : 90-(a+1+m)=90-(a+(m+1)) := by omega
    have endpoint : 90-(a+(m+1))+m=89-a := by omega
    rw [first,last s, next,origin,endpoint]
    simp only [reverseBoard,Nat.add_comm]

theorem known_reverse {s : Nat → Bool} {w : Nat} (known : Known s 90 w) :
    Known (reverseBoard s) 90 (reverseMask w) := by
  intro j valid
  obtain ⟨bound,bit⟩ := decoded valid
  exact ⟨bound,(known (89-j) bit).2⟩

theorem missing_reverse {s : Nat → Bool} {w : Nat}
    (missing : ∀ i < 90, w.testBit i = true → s i = false) :
    ∀ j < 90, (reverseMask w).testBit j = true → reverseBoard s j = false := by
  intro j _ valid
  obtain ⟨bound,bit⟩ := decoded valid
  exact missing (89-j) (by omega) bit

theorem transport {l r req off : Nat}
    (other : Excluded r l (reverseMask req) (reverseMask off)) :
    Excluded l r req off := by
  intro s free left right known missing
  exact other (reverseBoard s) (reflected_free free)
    ((reflected_count s 0 45 (by decide)).trans right)
    ((reflected_count s 45 45 (by decide)).trans left)
    (known_reverse known) (missing_reverse missing)

def Bounded (upper required absent : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known s 90 required →
    (∀ i < 90, absent.testBit i = true → s i = false) → count s 0 90 ≤ upper

theorem transport_upper {u req off : Nat}
    (other : Bounded u (reverseMask req) (reverseMask off)) : Bounded u req off := by
  intro s free known missing
  have upper := other (reverseBoard s) (reflected_free free) (known_reverse known) (missing_reverse missing)
  have countEq := reflected_count s 0 90 (by decide)
  omega

end Erdos142Interval90.ReflectedExterior
