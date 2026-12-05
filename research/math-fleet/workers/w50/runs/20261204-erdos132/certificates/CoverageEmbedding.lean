import CoverageCore
import PatternRestriction

namespace Erdos132.Coverage
open Erdos132.PatternRestriction

/-- A positive kernel evaluation supplies both injections and all edge facts
needed by the planar restriction and multiplicity transfer theorems. -/
def embeddingOfValid {m n : Nat} {hn : 0 < n} {small large word : Nat}
    (h : Valid m n hn small large word) : Embedding (packed m small) (packed n large) where
  site := ⟨site hn word, h.1⟩
  colour := ⟨colour word, h.2.1⟩
  edges := by
    intro i j hij
    change label (packed n large) (site hn word i) (site hn word j) =
      colour word (label (packed m small) i j)
    simpa only [label, lower, upper, min_def, max_def] using h.2.2 i j hij

theorem excludedOfValid {m n : Nat} {hn : 0 < n} {small large word : Nat}
    (h : Valid m n hn small large word) (smallExcluded : ¬ Realizable (packed m small)) :
    ¬ Realizable (packed n large) := forbidden_subpattern (embeddingOfValid h) smallExcluded

end Erdos132.Coverage

#print axioms Erdos132.Coverage.excludedOfValid
