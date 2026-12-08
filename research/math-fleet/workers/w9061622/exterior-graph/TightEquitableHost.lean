module

public import LargeEquitableHost
public import TightConnectedPair

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- A nonempty family of whole odd leave squares, each of whose core
vertices has two exterior neighbors, cannot have quotient degree ≥256. -/
theorem tight_equitable_host_excluded (F : Family p s q) (hp : 0<p) (even : q%2=0) (large : 256≤q) :
    False := by
  have gap := large_host_principal_gap F hp even (by omega)
  have ext := graph_exterior_bound F hp even
  have size := QuotientSpectrum.large_exterior_bound q s (by omega) even ext.1 ext.2
  obtain ⟨a,b,alpha,beta,gamma,delta,amin,alt,mass,ca,cb,mix,As,Bs,wedge,_⟩ := equitable_exterior_counts F even gap
  have population := pair_class_size F (Nat.ne_of_lt alt)
  exact TightEquitableCounts.large_connected_pair q (4*p) a b (weightCount F a) (weightCount F b)
    alpha beta gamma delta large amin alt (by omega) ca cb (by omega) As Bs mix wedge

#print axioms tight_equitable_host_excluded

end Erdos552.ExteriorGraph
