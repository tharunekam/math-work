import SuffixRank18
import AllExpandTo22
import AllBoardsWith22
import FourRankWinners

namespace Erdos142Interval90.SparseMidpoint.FourSites
open Erdos142Interval90.SparseMidpoint

theorem classified_half {s : Nat → Bool} (free : Free s 45)
    (large : 22 ≤ (List.range 45).countP s) (small : (List.range 12).countP s ≤ 4) :
    (List.range 45).countP s = 22 ∧ ∃ w ∈ rightWords22, Known s 45 w := by
  have total := count_split s 12 33
  have high : 18 ≤ (List.range 33).countP (fun j => s (12+j)) := by omega
  obtain ⟨q,listed,seed⟩ := suffix_rank_eighteen (free_offset free 12 33 (by decide)) high
  obtain ⟨w,member,known⟩ := all_expand q listed s free large (known_offset seed (by decide)) (by simp)
  have cap := count_at_most_22 free known small (List.all_eq_true.mp all_room w member)
  exact ⟨by omega,w,member,known⟩

theorem every_extremizer {s : Nat → Bool} (free : Free s 90)
    (large : 22 ≤ (List.range 45).countP (fun j => s (45+j)))
    (small : (List.range 12).countP (fun j => s (45+j)) ≤ 4)
    (forty : 40 ≤ (List.range 90).countP s) :
    ∃ w ∈ winningWords, ∀ i < 90, s i = w.testBit i := by
  let t := fun i => s (45+i)
  have half : Free t 45 := free_offset free 45 45 (by decide)
  obtain ⟨cap,w,member,known⟩ := classified_half half large small
  have sum : (List.range 90).countP s = (List.range 45).countP s + (List.range 45).countP t :=
    count_split s 45 45
  have enough : 18 ≤ (List.range 45).countP s := by omega
  obtain ⟨v,listed,inside⟩ := all_cover w member s free known enough
  exact ⟨v,listed,winner_cannot_grow listed free inside⟩

#print axioms classified_half
#print axioms every_extremizer
end Erdos142Interval90.SparseMidpoint.FourSites
