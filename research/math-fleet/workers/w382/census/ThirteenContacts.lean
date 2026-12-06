import TwoBlockCensus
import DensePopulation
import FixedFringe

namespace Erdos142Interval90.ThirteenContacts
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.FixedFringe

/-- The complete right-hand masks are recorded in their original physical coordinates. -/
def accepts (cs : List Certificate) (tail code : Nat) : Bool :=
  cs.any (fun c => decide (c.fixed = ((tail + code / 4194304) <<< 22)))

def Covered (k : Nat) (cs : List Certificate) (tail : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → mask s 22 23 = tail → count s 45 45 = k →
    ∃ c ∈ cs, c.fixed = ((mask s 22 68) <<< 22)

theorem of_check {tail k : Nat} {cs : List Certificate}
    (short : (tail <<< 22) < 2^45)
    {score : Nat → Nat → Nat → Nat} (valid : ValidScore 90 score)
    (rules : Nat → List (ForwardCapped.Rule 90))
    (checked : classify score (accepts cs tail) rules 45 45 (tail <<< 22)
      (PrefixCatalogue.bans rules (tail <<< 22) 45) 0 k = true) : Covered k cs tail := by
  intro s free actual size
  have past (i : Nat) (on : (tail <<< 22).testBit i = true) : s i = true := by
    by_cases early : i < 45
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at on
      have original := mask_testBit s 22 23 (i-22) (by omega)
      rw [actual, show 22+(i-22) = i by omega] at original
      exact original.symm.trans on.2
    · have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le short
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
      exact False.elim (Bool.noConfusion (on.symm.trans off))
  have result := AvailabilityCatalogue.complete rules free (valid s free) 45 45 (tail <<< 22)
    (PrefixCatalogue.bans rules (tail <<< 22) 45) 0 k (by decide) past
    (PrefixCatalogue.bans_sound rules free past 45) size.symm checked
  simp only [Nat.zero_add, accepts, List.any_eq_true] at result
  obtain ⟨c, mem, equal⟩ := result
  refine ⟨c, mem, ?_⟩
  have board := PrefixCatalogue.mask_append s 22 23 45
  change mask s 22 68 = mask s 22 23 + 8388608 * mask s 45 45 at board
  have ratio : 35184372088832 * mask s 45 45 / 4194304 = 8388608 * mask s 45 45 := by omega
  have eq := of_decide_eq_true equal
  change c.fixed = ((tail + 35184372088832 * mask s 45 45 / 4194304) <<< 22) at eq
  simpa only [ratio, ←actual, ←board] using eq

def Listed (k : Nat) (cs : List Certificate) (tails : List Nat) : Prop :=
  ∀ tail ∈ tails, Covered k cs tail

theorem one {k t : Nat} {cs : List Certificate} (h : Covered k cs t) : Listed k cs [t] := by
  intro tail mem
  have equal : tail = t := List.mem_singleton.mp mem
  subst tail
  exact h

theorem join {k : Nat} {cs : List Certificate} {xs ys : List Nat}
    (a : Listed k cs xs) (b : Listed k cs ys) : Listed k cs (xs ++ ys) := by
  intro t mem
  rcases List.mem_append.mp mem with left | right
  · exact a t left
  · exact b t right

theorem front {k b : Nat} {cs : List Certificate} {tails : List Nat}
    (classified : Erdos142Interval90.TruthColumns.validMasks 23 13 = TwoBlockCensus.listed tails)
    (all : Listed k cs tails) (checked : cs.all (Certificate.check b) = true)
    {s : Nat → Bool} (free : Free s 90) (size : count s 22 23 = 13)
    (right : count s 45 45 = k) : count s 0 22 ≤ b := by
  have half : Free s 45 := by
    intro a d pos room
    exact free a d pos (by omega)
  have mem := TwoBlockCensus.whole_tail half size tails classified
  obtain ⟨c,member,fixed⟩ := all _ mem s free rfl right
  apply FixedFringe.family free checked member
  intro i room hit
  rw [fixed] at hit
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  have actual := mask_testBit s 22 68 (i-22) (by omega)
  rw [show 22+(i-22) = i by omega] at actual
  exact actual.symm.trans hit.2

/-- An exact right-population bound remains valid if additional right sites are selected. -/
theorem front_of_at_least {k b : Nat}
    (exactFront : ∀ {u : Nat → Bool}, Free u 90 → count u 22 23 = 13 →
      count u 45 45 = k → count u 0 22 ≤ b)
    {s : Nat → Bool} (free : Free s 90) (tail : count s 22 23 = 13)
    (enough : k ≤ count s 45 45) : count s 0 22 ≤ b := by
  obtain ⟨t, exactSize, sub⟩ := thin s 45 45 k enough
  let u := fun i => if i < 45 then s i else t i
  have sub' {i : Nat} (h : u i = true) : s i = true := by
    by_cases early : i < 45
    · simpa only [u, if_pos early] using h
    · exact sub i (by simpa only [u, if_neg early] using h)
  have safe : Free u 90 := by
    intro a d pos room p q r v
    exact free a d pos room (sub' p) (sub' q) (sub' r) (sub' v)
  have first : count u 0 22 = count s 0 22 := by
    apply count_agree
    intro i _ last
    simp only [u, if_pos (by omega : i < 45)]
  have middle : count u 22 23 = count s 22 23 := by
    apply count_agree
    intro i _ last
    simp only [u, if_pos (by omega : i < 45)]
  have last : count u 45 45 = count t 45 45 := by
    apply count_agree
    intro i afterStart _
    simp only [u, if_neg (by omega : ¬i < 45)]
  have h := exactFront safe (middle.trans tail) (last.trans exactSize)
  simpa only [first] using h

end Erdos142Interval90.ThirteenContacts
