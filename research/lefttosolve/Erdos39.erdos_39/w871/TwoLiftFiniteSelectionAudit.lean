prelude
import TwoLiftFiniteSelection

#print axioms Erdos39.ArcOriginSelection.exact_origin_frequency
#print axioms Erdos39.ArcOriginSelection.shifted_vertex_incidences
#print axioms Erdos39.TwoLiftFiniteSelection.select
#eval (((Erdos39.ArcOriginSelection.originList 12).filter
  (Erdos39.ArcOriginSelection.accepts 12 1 5)))
