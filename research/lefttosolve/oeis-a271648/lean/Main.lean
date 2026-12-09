import SourceCount
import WordCount
import TransferCertificate

namespace OeisA271648

/-- Shar's sextic for the cardinality of the actual host permutations. -/
theorem main : SourceConjecture := by
  intro n hn
  have h := Transfer.graph_formula n hn
  rw [← Closure.countWords_eq_walk, ← countHosts_eq_countWords] at h
  exact_mod_cast h

end OeisA271648
