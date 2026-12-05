prelude
import Init.Data.Bool

namespace W163.RepeatedSum

def tri (a b c : Bool) : Bool := a ^^ (b ^^ c)

/-- Two equal primitive triangle signs give a consistent fiber triangle. -/
theorem fiber_triangle (a b c d e f : Bool) :
    tri a b c = tri d e f →
    ((a ^^ d) ^^ ((b ^^ e) ^^ (c ^^ f))) = false := by
  unfold tri
  decide +revert

/-- The repeated edge at a rectangle corner forces the opposite fiber equation. -/
theorem force_fiber (p q z alpha beta : Bool) :
    tri p z alpha = tri q z beta → (p ^^ q) = (alpha ^^ beta) := by
  unfold tri
  decide +revert

/-- Translated triangles sharing their diagonal give the parallelogram relation. -/
theorem translated_diagonal (ac cc' ac' c'a' a'a : Bool) :
    tri ac cc' ac' = tri c'a' a'a ac' →
      (ac ^^ c'a') = (cc' ^^ a'a) := by
  unfold tri
  decide +revert

/-- Fiber equations and the parallelogram relation make horizontal duplicates agree. -/
theorem parallel_transport (p q p' q' aa' cc' bb' ac a'c' : Bool) :
    (p ^^ p') = (aa' ^^ bb') →
    (q ^^ q') = (cc' ^^ bb') →
    (ac ^^ a'c') = (aa' ^^ cc') →
    tri p q ac = tri p' q' a'c' := by
  unfold tri
  decide +revert

/-- Mixed duplicates agree by the equality of the translated primitive triangles. -/
theorem mixed_transport (p q p' q' ad cd be bh ac eh : Bool) :
    (p ^^ p') = (ad ^^ be) →
    (q ^^ q') = (cd ^^ bh) →
    tri ac ad cd = tri eh be bh →
    tri p q ac = tri p' q' eh := by
  unfold tri
  decide +revert

/-- Two potentials inducing the same edge label have equal differences at its endpoints. -/
theorem edge_difference (p q p' q' c : Bool) :
    tri p q c = tri p' q' c → (p ^^ p') = (q ^^ q') := by
  unfold tri
  decide +revert

#print axioms fiber_triangle
#print axioms force_fiber
#print axioms translated_diagonal
#print axioms parallel_transport
#print axioms mixed_transport
#print axioms edge_difference

end W163.RepeatedSum
