import CentralFibre
import PackedFree

namespace Erdos142Interval90.CentralCapacity
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CentralFibre
open Erdos142Interval90.TruthColumns

theorem contains_of_mask {s : Nat → Bool} {core : Nat}
    (selected : mask s 45 45 &&& core = core) : RightContains s core := by
  intro j inside bit
  have h := congrArg (fun w : Nat => w.testBit j) selected
  simpa only [Nat.testBit_and, bit, Bool.and_true, mask_testBit s 45 45 j inside] using h

theorem strict_upper {core k : Nat} (empty : Alternatives core k [])
    {s : Nat → Bool} (free : Free s 90) (selected : mask s 45 45 &&& core = core) :
    count s 0 45 < k := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨_, impossible, _⟩ := empty free (contains_of_mask selected) enough
  cases impossible

def Attains (core k : Nat) : Prop :=
  ∃ s : Nat → Bool, Free s 90 ∧ RightContains s core ∧ count s 0 45 = k

theorem of_word (word core k : Nat)
    (safe : PackedFree.check 90 word = true)
    (core_present : mask word.testBit 45 45 &&& core = core)
    (population : count word.testBit 0 45 = k) : Attains core k :=
  ⟨word.testBit, PackedFree.sound 90 word safe, contains_of_mask core_present, population⟩

/-- For each omitted site, a physical board attains the threshold that the full support excludes. -/
def EveryDeletion (core k : Nat) (sites : List Nat) : Prop :=
  ∀ j ∈ sites, Attains (core - 2^j) k

theorem deletion_nil (core k : Nat) : EveryDeletion core k [] := by
  intro j empty
  cases empty

theorem deletion_cons {core k j : Nat} {sites : List Nat}
    (here : Attains (core - 2^j) k) (later : EveryDeletion core k sites) :
    EveryDeletion core k (j :: sites) := by
  intro i inside
  rcases List.mem_cons.mp inside with same | tail
  · subst i
    exact here
  · exact later i tail

end Erdos142Interval90.CentralCapacity
