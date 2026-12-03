import SourceBridge
import Dominance
import Global
import Finite
import Indexing
import Prefix

/-! The corrected infinite tail of the original divisor-pair record sequence.
The literal original threshold was already disproved by xor2k (PR 113447).
The credited finite prefix identifies the sharp endpoint; the new proof below
excludes every larger counterexample, without a search cutoff. -/
namespace A379773

theorem corrected_tail : ∀ k : ℕ, 293388480000 < k →
    OMA.S_oeis_a379773.IsRecord k → OMA.S_oeis_a379773.InA286708 k := by
  intro k hb hr
  by_contra hn
  obtain ⟨es, hs, hv, hd⟩ := source_counterexample k hb hr hn
  have hc := capped_of_not_dominated es hs hd
  by_cases hlarge : 17 ≤ es.length
  · exact hd (large_dominated es hs hc hlarge)
  · have hsmall : es.length ≤ 16 := by omega
    apply hd (finite_dominated es hs hc hsmall ?_)
    simpa only [hv] using hb

theorem corrected_indexed_tail : ∀ n : ℕ, 70 ≤ n →
    OMA.S_oeis_a379773.InA286708 (OMA.S_oeis_a379773.a n) :=
  indexed_tail_of_threshold Prefix.a_69_eq_BOUND corrected_tail

theorem sharp_boundary_record : OMA.S_oeis_a379773.IsRecord 293388480000 := by
  have h := Nat.nth_mem_of_infinite infinite_records 68
  change OMA.S_oeis_a379773.IsRecord (OMA.S_oeis_a379773.a 69) at h
  simpa only [Prefix.a_69_eq_BOUND, Prefix.BOUND] using h

theorem sharp_boundary_not_powerful : ¬ OMA.S_oeis_a379773.InA286708 293388480000 := by
  intro h
  have h121 := h.2.2 11 (by norm_num) (by norm_num)
  norm_num at h121

end A379773
