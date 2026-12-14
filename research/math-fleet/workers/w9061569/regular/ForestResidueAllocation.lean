import Mathlib

namespace Erdos552

/-- The side of a forest cut fixes its edge assignment modulo three. -/
theorem forest_cut_residue (a I x m : ℤ) (h : a=3*m+I+x) :
    (a-I)%3=x%3 := by omega

/-- Both endpoint residues must fit into one edge demand, and the remainder is in packets. -/
theorem forest_edge_packets (w x y s t : ℕ)
    (h : w=x+y) (hs : x%3=s) (ht : y%3=t) :
    s+t ≤ w ∧ w=s+t+3*(x/3+y/3) := by omega

/-- Vertex capacities also decompose into fixed residues and packets. -/
theorem forest_vertex_packets {ι : Type*} (S : Finset ι) (a m : ℕ)
    (x s q : ι → ℕ)
    (hx : ∀ i ∈ S, x i=s i+3*q i)
    (ha : a=3*m+∑ i ∈ S,x i) :
    a=(∑ i ∈ S,s i)+3*(m+∑ i ∈ S,q i) := by
  have hsum : (∑ i ∈ S,x i) = (∑ i ∈ S,s i)+3*(∑ i ∈ S,q i) := by
    calc
      (∑ i ∈ S,x i) = ∑ i ∈ S,(s i+3*q i) := Finset.sum_congr rfl hx
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

/-- Feasible packet assignments reconstruct exact original edge counts. -/
theorem forest_packet_reconstruction (w s t p q : ℕ)
    (h : w=s+t+3*(p+q)) (hs : s<3) (ht : t<3) :
    (s+3*p)+(t+3*q)=w ∧ (s+3*p)%3=s ∧ (t+3*q)%3=t := by omega

/-- A four-class path passes separate residue bounds, but its central edge does not fit. -/
theorem forest_cut_separation (x y : ℕ)
    (hx : x%3=2) (hy : y%3=2) (h : x+y=1) :
    False := by omega

/-- At a middle class two individually feasible edge residues can exceed its capacity. -/
theorem forest_vertex_separation (x y m : ℕ)
    (hx : x%3=1) (hy : y%3=2) (h : 0=3*m+x+y) :
    False := by omega

/-- The final packet Hall condition can fail even after all local residue checks. -/
theorem forest_packet_separation (x y : ℕ) (hx : x≤0) (hy : y≤0) (h : x+y=1) :
    False := by omega

end Erdos552

#print axioms Erdos552.forest_cut_residue
#print axioms Erdos552.forest_edge_packets
#print axioms Erdos552.forest_vertex_packets
#print axioms Erdos552.forest_packet_reconstruction
#print axioms Erdos552.forest_cut_separation
#print axioms Erdos552.forest_vertex_separation
#print axioms Erdos552.forest_packet_separation
