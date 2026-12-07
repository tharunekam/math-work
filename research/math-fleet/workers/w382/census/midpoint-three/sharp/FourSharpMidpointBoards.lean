import SuffixRank18
import AllSuffixExtensions
import SparseHalfRankLimit
import AllSharpOpposites
import SharpMaximal

namespace Erdos142Interval90.SparseMidpoint

private theorem dense_suffix_witness {s : Nat → Bool} (free : Free s 45)
    (large : 21 ≤ (List.range 45).countP s)
    (dense : 18 ≤ (List.range 33).countP (fun j => s (12+j))) :
    ∃ w ∈ rightWords, Known s 45 w := by
  obtain ⟨seed,member,known⟩ := suffix_rank_eighteen (free_offset free 12 33 (by decide)) dense
  exact all_suffix_words _ member s free large (known_offset known (by decide)) (by simp)

theorem every_attaining_board {s : Nat → Bool} (free : Free s 90)
    (large : 21 ≤ (List.range 45).countP (fun j => s (45+j)))
    (sparse : (List.range 12).countP (fun j => s (45+j)) ≤ 3)
    (forty : 40 ≤ (List.range 90).countP s) :
    ∃ w ∈ sharpWords, ∀ i < 90, s i = w.testBit i := by
  let t := fun j => s (45+j)
  have half : Free t 45 := free_offset free 45 45 (by decide)
  change 21 ≤ (List.range 45).countP t at large
  change (List.range 12).countP t ≤ 3 at sparse
  have decomposition := count_split t 12 33
  have dense : 18 ≤ (List.range 33).countP (fun j => t (12+j)) := by omega
  obtain ⟨w,member,positive⟩ := dense_suffix_witness half large dense
  have ceiling := sparse_cap_of_test half positive sparse (List.all_eq_true.mp checked_half_limits w member)
  have sum : (List.range 90).countP s = (List.range 45).countP s + (List.range 45).countP t :=
    count_split s 45 45
  have enough : 19 ≤ (List.range 45).countP s := by omega
  obtain ⟨u,listed,known⟩ := all_sharp_words w member s free positive enough
  exact ⟨u,listed,SharpMaximal.maximal listed free known⟩

#print axioms every_attaining_board
end Erdos142Interval90.SparseMidpoint
