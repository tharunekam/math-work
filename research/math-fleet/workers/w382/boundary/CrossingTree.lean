import ExactPrefixCapacity
import AvailabilityCatalogue

namespace Erdos142Interval90.Boundary.CrossingTree
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask

/-- For an exact first-half word, every free completion supported on the given
right-half mask has at most b selected right-hand positions. -/
def Bounded (left available b : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  mask s 0 45 = left →
  (∀ i < 45, s (45+i) = true → available.testBit i = true) → count s 45 45 ≤ b

theorem local_leaf {left available b : Nat} (h : Local 45 available b) : Bounded left available b := by
  intro s free _ supported
  let u := fun i => s (45+i)
  have inside : Free u 45 := free_translate free (by decide : 45+45≤90)
  have result := h u inside supported
  simpa only [u,count_translate,Nat.add_zero] using result

def Reason (left available b site : Nat) : Prop :=
  if site < 45 then left.testBit site = true
  else Bounded left (available ^^^ 2^(site-45)) b

theorem split {left available b a d : Nat} (positive : 0 < d) (inside : a+3*d < 90)
    (h0 : Reason left available b a) (h1 : Reason left available b (a+d))
    (h2 : Reason left available b (a+2*d)) (h3 : Reason left available b (a+3*d)) :
    Bounded left available b := by
  intro s free origin supported
  by_contra many
  have on (j : Nat) (why : Reason left available b j) : s j = true := by
    by_cases early : j < 45
    · have fixed : left.testBit j = true := by simpa only [Reason,if_pos early] using why
      have actual := mask_testBit s 0 45 j early
      rw [origin,Nat.zero_add] at actual
      exact actual.symm.trans fixed
    · have child : Bounded left (available ^^^ 2^(j-45)) b := by
        simpa only [Reason,if_neg early] using why
      cases chosen : s j with
      | true => rfl
      | false =>
        exfalso
        apply many
        apply child s free origin
        intro i within selected
        have other : j-45 ≠ i := by
          intro same
          have point : 45+i = j := by omega
          rw [point,chosen] at selected
          contradiction
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne other,supported i within selected]
        decide
  exact free a d positive inside (on _ h0) (on _ h1) (on _ h2) (on _ h3)

theorem original {s : Nat → Bool} {left b : Nat} (free : Free s 90) (exactLeft : mask s 0 45 = left)
    (tree : Bounded left (ExactPrefix.availability left) b) :
    count s 0 90 ≤ count s 0 45 + b := by
  have right := tree s free exactLeft (fun i within on => by
    rw [← exactLeft]
    exact ExactPrefix.early_available free within on)
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.Boundary.CrossingTree
