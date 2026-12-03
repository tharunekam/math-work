import FiniteAssembly
import CheckRank1
import CheckRank2
import CheckRank3
import CheckRank4
import CheckRank5
import CheckRank6
import CheckRank7
import CheckRank8
import CheckRank9
import CheckRank10
import CheckRank11
import CheckRank12
import CheckRank13
import CheckRank14
import CheckRank15
import CheckRank16

namespace A379773.FiniteBox

private theorem coverage_1 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 9) :
    search FiniteBank.oracle h (capBounds 1).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames1_correct]
  interval_cases h
  · exact run_1_2
  · exact run_1_3
  · exact run_1_4
  · exact run_1_5
  · exact run_1_6
  · exact run_1_7
  · exact run_1_8
  · exact run_1_9

private theorem coverage_2 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 9) :
    search FiniteBank.oracle h (capBounds 2).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames2_correct]
  interval_cases h
  · exact run_2_2
  · exact run_2_3
  · exact run_2_4
  · exact run_2_5
  · exact run_2_6
  · exact run_2_7
  · exact run_2_8
  · exact run_2_9

private theorem coverage_3 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 3).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames3_correct]
  interval_cases h
  · exact run_3_2
  · exact run_3_3
  · exact run_3_4
  · exact run_3_5
  · exact run_3_6
  · exact run_3_7

private theorem coverage_4 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 4).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames4_correct]
  interval_cases h
  · exact run_4_2
  · exact run_4_3
  · exact run_4_4
  · exact run_4_5
  · exact run_4_6
  · exact run_4_7

private theorem coverage_5 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 5).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames5_correct]
  interval_cases h
  · exact run_5_2
  · exact run_5_3
  · exact run_5_4
  · exact run_5_5
  · exact run_5_6
  · exact run_5_7

private theorem coverage_6 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 6).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames6_correct]
  interval_cases h
  · exact run_6_2
  · exact run_6_3
  · exact run_6_4
  · exact run_6_5
  · exact run_6_6
  · exact run_6_7

private theorem coverage_7 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 7).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames7_correct]
  interval_cases h
  · exact run_7_2
  · exact run_7_3
  · exact run_7_4
  · exact run_7_5
  · exact run_7_6
  · exact run_7_7

private theorem coverage_8 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 8).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames8_correct]
  interval_cases h
  · exact run_8_2
  · exact run_8_3
  · exact run_8_4
  · exact run_8_5
  · exact run_8_6
  · exact run_8_7

private theorem coverage_9 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 9).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames9_correct]
  interval_cases h
  · exact run_9_2
  · exact run_9_3
  · exact run_9_4
  · exact run_9_5
  · exact run_9_6
  · exact run_9_7

private theorem coverage_10 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 10).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames10_correct]
  interval_cases h
  · exact run_10_2
  · exact run_10_3
  · exact run_10_4
  · exact run_10_5
  · exact run_10_6
  · exact run_10_7

private theorem coverage_11 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 11).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames11_correct]
  interval_cases h
  · exact run_11_2
  · exact run_11_3
  · exact run_11_4
  · exact run_11_5
  · exact run_11_6
  · exact run_11_7

private theorem coverage_12 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 12).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames12_correct]
  interval_cases h
  · exact run_12_2
  · exact run_12_3
  · exact run_12_4
  · exact run_12_5
  · exact run_12_6
  · exact run_12_7

private theorem coverage_13 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 13).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames13_correct]
  interval_cases h
  · exact run_13_2
  · exact run_13_3
  · exact run_13_4
  · exact run_13_5
  · exact run_13_6
  · exact run_13_7

private theorem coverage_14 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 14).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames14_correct]
  interval_cases h
  · exact run_14_2
  · exact run_14_3
  · exact run_14_4
  · exact run_14_5
  · exact run_14_6
  · exact run_14_7

private theorem coverage_15 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 15).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames15_correct]
  interval_cases h
  · exact run_15_2
  · exact run_15_3
  · exact run_15_4
  · exact run_15_5
  · exact run_15_6
  · exact run_15_7

private theorem coverage_16 (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ 7) :
    search FiniteBank.oracle h (capBounds 16).dropLast.reverse [] h = true := by
  rw [← fast_eq_search, frames16_correct]
  interval_cases h
  · exact run_16_2
  · exact run_16_3
  · exact run_16_4
  · exact run_16_5
  · exact run_16_6
  · exact run_16_7

theorem verified_coverage (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 16) (h : ℕ)
    (hh : 2 ≤ h) (hc : h ≤ (capBounds r)[r-1]!) :
    search FiniteBank.oracle h (capBounds r).dropLast.reverse [] h = true := by
  interval_cases r
  · exact coverage_1 h hh hc
  · exact coverage_2 h hh hc
  · exact coverage_3 h hh hc
  · exact coverage_4 h hh hc
  · exact coverage_5 h hh hc
  · exact coverage_6 h hh hc
  · exact coverage_7 h hh hc
  · exact coverage_8 h hh hc
  · exact coverage_9 h hh hc
  · exact coverage_10 h hh hc
  · exact coverage_11 h hh hc
  · exact coverage_12 h hh hc
  · exact coverage_13 h hh hc
  · exact coverage_14 h hh hc
  · exact coverage_15 h hh hc
  · exact coverage_16 h hh hc

end A379773.FiniteBox

namespace A379773

theorem finite_dominated (es : List ℕ) (hs : Shape es) (hc : Capped es)
    (hlen : es.length ≤ 16) (hb : 293388480000 < value (es++[1])) : Dominated es :=
  finite_of_coverage FiniteBank.oracle FiniteBank.oracle_sound FiniteBox.verified_coverage es hs hc hlen hb

end A379773
