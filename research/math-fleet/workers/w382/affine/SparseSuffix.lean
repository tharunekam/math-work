import AdjacentBank
import ShardedCover
import WindowBound90
import IntervalMonotone
import CatalogueCNF

namespace Erdos142Interval90.SparseSuffix
open FourTermInterval FourTermInterval.Endpoint FourTermInterval.AffineCover
open Erdos142Interval90.AdjacentHalves Erdos142Interval90.CatalogueCNF

def restrictPrefix (s : Nat → Bool) (m i : Nat) : Bool :=
  if i < 45 then m.testBit i else s i

theorem free_restrict {s : Nat → Bool} {m : Nat} (free : Free s 90)
    (selected : Contains s 45 m) : Free (restrictPrefix s m) 90 := by
  have sub (i : Nat) (h : restrictPrefix s m i = true) : s i = true := by
    by_cases lo : i < 45
    · apply selected i lo
      simpa only [restrictPrefix,if_pos lo] using h
    · simpa only [restrictPrefix,if_neg lo] using h
  intro a d hd hi p q r t
  exact free a d hd hi (sub _ p) (sub _ q) (sub _ r) (sub _ t)

/-- An affine certificate proved with the smaller left mask fixed exactly bounds
the right interval of every original selector containing that mask. -/
theorem suffix_of_branch {m height k : Nat} (mass : count m.testBit 0 45 = height)
    (certificate : ConditionalBranch bounds 90 (height+k) (sites m true) (sites m false))
    {s : Nat → Bool} (free : Free s 90) (selected : Contains s 45 m) :
    count s 45 45 ≤ k := by
  let trimmed := restrictPrefix s m
  have pinned {b : Bool} {i : Nat} (mem : i ∈ sites m b) : trimmed i = b := by
    obtain ⟨within,bit⟩ := List.mem_filter.mp mem
    have inside := List.mem_range.mp within
    simpa only [trimmed,restrictPrefix,if_pos inside] using (beq_iff_eq.mp bit : m.testBit i = b)
  have total := certificate bounds_sound trimmed (free_restrict free selected)
    (fun _ h => pinned h) (fun _ h => pinned h)
  have left : count trimmed 0 45 = count m.testBit 0 45 := by
    apply count_agree
    intro i _ hi
    simp only [trimmed,restrictPrefix,if_pos (show i < 45 by omega)]
  have right : count trimmed 45 45 = count s 45 45 := by
    apply count_agree
    intro i hi _
    simp only [trimmed,restrictPrefix,if_neg (show ¬i<45 by omega)]
  have split := count_append trimmed 0 45 45
  change count trimmed 0 90 = count trimmed 0 45 + count trimmed 45 45 at split
  omega

#print axioms free_restrict
#print axioms suffix_of_branch
end Erdos142Interval90.SparseSuffix
