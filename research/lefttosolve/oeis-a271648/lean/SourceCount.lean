import HostWordCount
import RecognizedComplete
import MarkedOccurrence

namespace OeisA271648

/-- The source counts host permutations, and the deterministic scanner counts
each such host through its unique uncolored event word. -/
theorem countHosts_eq_countWords (n : ℕ) :
    countHosts n = Scanner.countWords (2*n+3) := by
  apply Coding.countHosts_eq_countWords n
  · intro π h t
    simpa [Coding.openCols,Coding.openRows,forwardCut] using both_cut_widths h t
  · intro word h
    exact Coding.recognized_complete h
  · intro π word code
    exact (Marked.recognized_iff_containsPairs code).symm

end OeisA271648
