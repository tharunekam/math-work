import AnchorFrame
import PatternRestriction

namespace Erdos132.FiveColourAnchor
open Erdos132.PatternRestriction

/-- The normalized colours of an outside site's four anchor edges are literal
invariants of the same site and palette maps used by geometric realizability. -/
theorem embedding_signature {m n k l : Nat} {c : Colouring m k} {t : Colouring n l}
    (e : Embedding c t) (v : Frame (Fin m)) (distinct : v.Distinct)
    (x : Fin m) (outside : v.Avoids x) :
    signature (label t) (v.map e.site) (e.site x) = signature (label c) v x :=
  signature_transport (label c) (label t) e.site e.colour e.colour.injective e.edges
    v distinct x outside

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.embedding_signature
