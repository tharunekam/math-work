import AnchoredReconstruction
import PatternRestriction

namespace Erdos132.FiveColourAnchor
open Erdos132.PatternRestriction

/-- The reconstructed witness has the exact site, hue and edge interface used
by the physical classification, including arbitrarily permuted vertex labels. -/
def asPhysicalEmbedding {m n : Nat} {c : Colouring m 5} {d : Colouring n 5}
    (w : Relabelling (label c) (label d)) : Embedding c d where
  site := ⟨w.site,w.site_inj⟩
  colour := ⟨w.hue,w.hue_inj⟩
  edges := w.edges

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.asPhysicalEmbedding
