import PhysicalMaskedDecision
import PackedFree

namespace Erdos142Interval90.EightSite
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.PhysicalMaskedDecision

def RightClaim (target on off : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  Known s on → (∀ i, off.testBit i = true → s i = false) → count s 45 45 ≤ target

theorem fork {target on off j : Nat} (inside : j < 90)
    (no : RightClaim target on (off ||| 2^j)) (yes : RightClaim target (on ||| 2^j) off) :
    RightClaim target on off := by
  intro s free held absent
  cases pick : s j with
  | false =>
    apply no s free held
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with earlier | same
    · exact absent i earlier
    · subst i
      exact pick
  | true =>
    apply yes s free _ absent
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with earlier | same
    · exact held i earlier
    · subst i
      exact ⟨inside, pick⟩


theorem checked (tree : Certificate) (target on off : Nat)
    (h : PhysicalMaskedDecision.check target on off tree = true) : RightClaim target on off := by
  intro s free held absent
  exact PhysicalMaskedDecision.sound free tree target on off held absent h

end Erdos142Interval90.EightSite
