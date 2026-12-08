module

public import EquitableExteriorWeights
public import LargeHostPrincipalGap
public import LargeConnectedPair
import all LowExteriorHosts

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

theorem pair_class_size (F : Family p s q) {a b : Nat} (diff : a≠b) :
    weightCount F a + weightCount F b≤s := by
  have go (l : List (Fin s)) :
      onList (weightGroup F a) l+onList (weightGroup F b) l≤l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons v l ih =>
      have both : weightGroup F a v+weightGroup F b v≤1 := by
        by_cases h : coreNeighbors F v=a
        · simp [weightGroup,h,diff]
        · by_cases k : coreNeighbors F v=b <;> simp [weightGroup,h,k,Ne.symm diff]
      change weightGroup F a v+onList (weightGroup F a) l+
        (weightGroup F b v+onList (weightGroup F b) l)≤l.length+1
      omega
  simpa only [weightCount,finiteSum,List.length_finRange] using go (List.finRange s)

/-- A nonempty family of whole odd leave squares, each of whose core
vertices has two exterior neighbors, cannot have quotient degree ≥4096. -/
theorem large_equitable_host_excluded (F : Family p s q) (hp : 0<p) (even : q%2=0) (large : 4096≤q) :
    False := by
  have gap := large_host_principal_gap F hp even (by omega)
  have ext := graph_exterior_bound F hp even
  have size := QuotientSpectrum.large_exterior_bound q s (by omega) even ext.1 ext.2
  obtain ⟨a,b,alpha,beta,gamma,delta,amin,alt,mass,ca,cb,mix,As,Bs,wedge,_⟩ := equitable_exterior_counts F even gap
  have population := pair_class_size F (Nat.ne_of_lt alt)
  exact EquitableCounts.large_connected_pair q (4*p) a b (weightCount F a) (weightCount F b)
    alpha beta gamma delta large amin alt (by omega) ca cb (by omega) As Bs mix wedge

#print axioms large_equitable_host_excluded

end Erdos552.ExteriorGraph
