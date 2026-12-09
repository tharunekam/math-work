import SortedWindow

namespace WilsonSortedWindow
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- All 57 candidate 28-prime support multiples through the level-26
witness have nonsquare discriminant. -/
theorem count_through_26_witness {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 1891859025782808017649) :
    (m*(m+1)).primeFactors.card < 28 := by
  let ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]
  exact no_count_sorted (t:=103) (u:=149) (M:=1891859025782808017649) ps
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms count_through_26_witness

/-- All 298 candidate 34-prime support multiples through the level-31
witness have nonsquare discriminant. -/
theorem count_through_31_witness {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 4041633927531596859200743719) :
    (m*(m+1)).primeFactors.card < 34 := by
  let ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
  exact no_count_sorted (t:=137) (u:=226) (M:=4041633927531596859200743719) ps
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms count_through_31_witness

/-- All 5 candidate 38-prime support multiples through the level-34
witness have nonsquare discriminant. -/
theorem count_through_34_witness {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 79677397220364096037340208310194) :
    (m*(m+1)).primeFactors.card < 38 := by
  let ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179]
  exact no_count_sorted (t:=157) (u:=179) (M:=79677397220364096037340208310194) ps
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms count_through_34_witness

end WilsonSortedWindow
