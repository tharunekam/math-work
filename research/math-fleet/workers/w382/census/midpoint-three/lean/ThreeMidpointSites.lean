import SuffixRank18
import AllSuffixExtensions
import AllMidpointOpposites
import SparseHalfRankLimit

namespace Erdos142Interval90.SparseMidpoint

theorem dense_suffix_member {s : Nat → Bool} (free : Free s 45)
    (large : 21 ≤ (List.range 45).countP s)
    (dense : 18 ≤ (List.range 33).countP (fun j => s (12+j))) :
    ∃ w ∈ rightWords, Known s 45 w := by
  obtain ⟨seed,member,known⟩ := suffix_rank_eighteen (free_offset free 12 33 (by decide)) dense
  exact all_suffix_words _ member s free large (known_offset known (by decide)) (by simp)

theorem sparse_three {s : Nat → Bool} (free : Free s 90)
    (large : 21 ≤ (List.range 45).countP (fun j => s (45+j)))
    (sparse : (List.range 12).countP (fun j => s (45+j)) ≤ 3) :
    (List.range 45).countP s ≤ 19 ∧
    (List.range 45).countP (fun j => s (45+j)) = 21 ∧
    (List.range 90).countP s ≤ 40 := by
  let t := fun j => s (45+j)
  have half : Free t 45 := free_offset free 45 45 (by decide)
  change 21 ≤ (List.range 45).countP t at large
  change (List.range 12).countP t ≤ 3 at sparse
  have add := count_split t 12 33
  have dense : 18 ≤ (List.range 33).countP (fun j => t (12+j)) := by omega
  obtain ⟨w,member,known⟩ := dense_suffix_member half large dense
  have opposite : (List.range 45).countP s ≤ 19 := all_right_words w member s free known
  have ceiling := sparse_cap_of_test half known sparse (List.all_eq_true.mp checked_half_limits w member)
  have whole : (List.range 90).countP s = (List.range 45).countP s + (List.range 45).countP t :=
    count_split s 45 45
  exact ⟨opposite,by omega,by omega⟩

#print axioms dense_suffix_member
#print axioms sparse_three
end Erdos142Interval90.SparseMidpoint
