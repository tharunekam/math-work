module

public import AllQuotientCases
public import UniversalPrincipalGap
public import RawModelOrder

@[expose] public section

namespace Erdos552.ExteriorGraph

/-- The quotient of any nonempty family of entire odd leave squares with
two exterior neighbors at every core vertex has degree zero. -/
theorem two_exterior_quotient_zero {p s q : Nat} (F : Family p s q) (hp : 0<p) (even : q%2=0) : q=0 :=
  quotient_zero_of_small_lower F hp even (fun h _ => universal_principal_gap F hp (by omega))

end Erdos552.ExteriorGraph

namespace Erdos552.RawSquareHost

/-- A nonempty collection of entire odd-degree leave squares in a finite
simple four-cycle-free graph, with exactly two neighbors outside the
collection at every marked vertex, consists of one cubic square. Its
whole host is one of the two explicit graphs on ten and eleven vertices. -/
theorem raw_two_exterior_classification {p s : Nat} (T : TwoExterior p s) (hp : 0<p) :
    (∀ i a,degree T.graph (Fin.castAdd s (T.label i a))=3) ∧ p=1 ∧
    ((s=6 ∧ HostCubic.IsModel (fun u v => T.graph.edge u v=true) 10) ∨
     (s=7 ∧ HostCubic.IsModel (fun u v => T.graph.edge u v=true) 11)) := by
  obtain ⟨q,even,deg,F,_,_⟩ := normalize_two_exterior T hp
  have zero := ExteriorGraph.two_exterior_quotient_zero F hp even
  rw [zero] at deg
  exact ⟨deg,cubic_raw_models T hp deg⟩

#print axioms Erdos552.ExteriorGraph.two_exterior_quotient_zero
#print axioms raw_two_exterior_classification

end Erdos552.RawSquareHost
