module
public import LowExteriorHosts
import all LowExteriorHosts
public import ExteriorIncidenceCounts
@[expose] public section
namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- Exact count of exterior vertices with a given number of core neighbors. -/
def weightCount (F : Family p s q) (i : Nat) := finiteSum (weightGroup F i)

private theorem six_cases (k : Nat) (cap : k≤6) :
    k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega

/-- Double-count all incidence endpoints after partitioning the exterior by weight. -/
theorem six_class_mass (F : Family p s q) (cap : ∀ v, coreNeighbors F v≤6) :
    weightCount F 1+2*weightCount F 2+3*weightCount F 3+4*weightCount F 4+
      5*weightCount F 5+6*weightCount F 6=8*p := by
  have h (v : Fin s) : weightGroup F 1 v+2*weightGroup F 2 v+3*weightGroup F 3 v+
      4*weightGroup F 4 v+5*weightGroup F 5 v+6*weightGroup F 6 v = coreNeighbors F v := by
    rcases six_cases _ (cap v) with h|h|h|h|h|h|h <;> simp [weightGroup,h]
  have total := sum_congr h
  simp only [sum_add,sum_scale,total_core_neighbors] at total
  exact total

theorem six_class_size (F : Family p s q) (cap : ∀ v, coreNeighbors F v≤6) :
    weightCount F 1+weightCount F 2+weightCount F 3+weightCount F 4+
      weightCount F 5+weightCount F 6≤s := by
  have h (v : Fin s) : weightGroup F 1 v+weightGroup F 2 v+weightGroup F 3 v+
      weightGroup F 4 v+weightGroup F 5 v+weightGroup F 6 v ≤ 1 := by
    rcases six_cases _ (cap v) with h|h|h|h|h|h|h <;> simp [weightGroup,h]
  have total := sum_mono h
  simp only [sum_add,sum_const,Nat.mul_one] at total
  exact total

private theorem unoccupied (F : Family p s q) (t : Nat) (h : weightCount F t=0) (v : Fin s) :
    coreNeighbors F v ≠ t := by
  intro hv
  have le := term_le (weightGroup F t) v
  change _ ≤ weightCount F t at le
  simp [weightGroup,hv,h] at le

/-- Exclusion of both incidence histograms at (q,p)=(2,3), directly on the host. -/
theorem triangle_histogram_excluded (F : Family 3 s 2)
    (hs : ExteriorIncidence.starClasses (weightCount F) ∨
      ExteriorIncidence.otherClasses (weightCount F)) : False := by
  apply triangle_distributions_impossible F
  rcases hs with h|h
  · obtain ⟨h1,h2,h3,_,_,_⟩ := h
    left
    refine ⟨?_,h1⟩
    intro v
    have cap := exterior_degree_cap F v
    change coreNeighbors F v≤4 at cap
    have := unoccupied F 2 h2 v
    have := unoccupied F 3 h3 v
    omega
  · obtain ⟨h1,h2,_,h4,_,_⟩ := h
    right
    refine ⟨?_,h2⟩
    intro v
    have cap := exterior_degree_cap F v
    change coreNeighbors F v≤4 at cap
    have := unoccupied F 1 h1 v
    have := unoccupied F 4 h4 v
    omega

theorem low_core_degree_cap (F : Family p s q) (hq : q=2 ∨ q=4)
    (upper : p≤q*(q+1)/2+1)
    (nonnegative : (q+1)*ExteriorIncidence.lambda q p≤8*p)
    (v : Fin s) : coreNeighbors F v≤6 := by
  have cap := exterior_degree_cap F v
  rcases hq with rfl|rfl
  · change p≤4 at upper
    change coreNeighbors F v ≤ 4*p/3 at cap
    omega
  · change 5*(4*p-21)≤8*p at nonnegative
    change coreNeighbors F v≤4*p/5 at cap
    omega

/-- Only edge balance and occupancy remain to construct the full incidence
counts from the input graph. Both smaller degree distributions are excluded. -/
theorem low_degree_from_incidence (F : Family p s q) (hq : q=2 ∨ q=4)
    (lo : q<p) (upper : p≤q*(q+1)/2+1) (size : s≤6*q+9)
    (positive : q*q+q+1 < 4*p) (nonnegative : (q+1)*ExteriorIncidence.lambda q p≤8*p)
    (inactive : ∀ i, 0<i → (4*p/(q+1)<i ∨ ExteriorIncidence.lambda q p≤i) → weightCount F i=0)
    (paired : ∀ i, 0<i → i<ExteriorIncidence.lambda q p →
      i*weightCount F i=(ExteriorIncidence.lambda q p-i)*weightCount F (ExteriorIncidence.lambda q p-i)) :
    False := by
  let cap := low_core_degree_cap F hq upper nonnegative
  let c : ExteriorIncidence.Counts q p s :=
    ⟨weightCount F,six_class_mass F cap,six_class_size F cap,inactive,paired⟩
  obtain ⟨qe,pe,classes⟩ := ExteriorIncidence.classify_low_counts q p s hq lo upper size positive nonnegative c
  subst q
  subst p
  exact triangle_histogram_excluded F classes

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.six_class_mass
#print axioms Erdos552.ExteriorGraph.six_class_size
#print axioms Erdos552.ExteriorGraph.triangle_histogram_excluded
#print axioms Erdos552.ExteriorGraph.low_degree_from_incidence
