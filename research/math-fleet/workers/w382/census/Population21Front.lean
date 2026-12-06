import TwoEndedTileScore
import PackedFree

namespace FourTermInterval.Population21Front
open FourTermInterval.Extrema Erdos142Interval90

def Reachable (key : Nat) : Prop := ∃ s : Nat → Bool,
  Free s 45 ∧ count s 0 45 = 21 ∧ mask s 0 12 = key

theorem witness {key word : Nat} (legal : PackedFree.check 45 word = true)
    (size : count word.testBit 0 45 = 21) (front : mask word.testBit 0 12 = key) :
    Reachable key := ⟨word.testBit, PackedFree.sound _ _ legal, size, front⟩

theorem obstructed {key a d : Nat} (positive : 0 < d) (inside : a+3*d < 12)
    (bits : key.testBit a = true ∧ key.testBit (a+d) = true ∧
      key.testBit (a+2*d) = true ∧ key.testBit (a+3*d) = true) : ¬Reachable key := by
  rintro ⟨s,free,_,origin⟩
  have chosen (j : Nat) (room : j < 12) (bit : key.testBit j = true) : s j = true := by
    have value := mask_testBit s 0 12 j room
    rw [origin,Nat.zero_add] at value
    exact value.symm.trans bit
  exact free a d positive (by omega) (chosen a (by omega) bits.1) (chosen _ (by omega) bits.2.1)
    (chosen _ (by omega) bits.2.2.1) (chosen _ inside bits.2.2.2)

/-- A decision on a contiguous range of initial twelve-bit masks. -/
structure Decisions (lo hi : Nat) where
  lookup : Nat → Bool
  correct : ∀ k, lo ≤ k → k < hi → (Reachable k ↔ lookup k = true)

def Decisions.yes (k : Nat) (proof : Reachable k) : Decisions k (k+1) where
  lookup := fun _ => true
  correct := by
    intro j lo hi
    have eq : j = k := by omega
    subst j
    exact ⟨fun _ => rfl, fun _ => proof⟩

def Decisions.no (k : Nat) (proof : ¬Reachable k) : Decisions k (k+1) where
  lookup := fun _ => false
  correct := by
    intro j lo hi
    have eq : j = k := by omega
    subst j
    exact ⟨fun h => False.elim (proof h), fun h => False.elim (Bool.noConfusion h)⟩

def Decisions.join {lo mid hi : Nat} (left : Decisions lo mid) (right : Decisions mid hi) :
    Decisions lo hi where
  lookup := fun k => if k < mid then left.lookup k else right.lookup k
  correct := by
    intro k lower upper
    by_cases below : k < mid
    · simpa only [if_pos below] using left.correct k lower below
    · simpa only [if_neg below] using right.correct k (by omega) upper

end FourTermInterval.Population21Front
