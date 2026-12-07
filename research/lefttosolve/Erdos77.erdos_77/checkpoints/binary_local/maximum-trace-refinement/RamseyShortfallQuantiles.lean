import RamseyGraphSelection
import RamseyGreedyGraph
import RamseyMixedMajority
import RamseySaturatedDegree

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every subset whose row shortfalls obey a common ceiling has bounded
cardinality if the graph contains no clique of order k+1. -/
theorem subset_shortfall_bound (d b D K L k : ℕ) (A : Finset V)
    (colors : d+b=Fintype.card V-1) (major : b≤d) (minimum : ∀ u,d≤G.degree u)
    (anchored : d*b≤(Fintype.card V-1)*D) (dense : 17*Fintype.card V≤20*d)
    (cap : ∀ u v,mixedCount G u v≤D) (rows : ∀ u∈A,rowShortfall G D u≤K)
    (positive : 1≤L) (radius : D+K≤L*(L-1)) (avoid : G.CliqueFree (k+1)) :
    17^k*A.card≤20^k*(k*L) := by
  classical
  apply Erdos77Greedy.clique_free_rate_on G A 17 20 L k (by decide) avoid
  intro S sub nonempty
  exact graph_subset_retention_on G d b D K L colors major minimum anchored dense cap
    positive radius S nonempty (fun u hu => rows u (sub hu))

/-- Count the entire low-shortfall tail of the degree-majority color.
The conclusion holds simultaneously for all integer choices of K and L. -/
theorem dense_shortfall_count (D k : ℕ) (order : 301≤Fintype.card V)
    (high : 8*D<Fintype.card V-1) (cap : ∀ u v,mixedCount G u v≤D)
    (avoid : G.CliqueFree (k+1)) (major : ∀ u,Gᶜ.degree u≤G.degree u) :
    ∀ K L : ℕ, 1≤L → D+K≤L*(L-1) →
      17^k*(Finset.univ.filter (fun u => rowShortfall G D u≤K)).card≤20^k*(k*L) := by
  classical
  intro K L positive radius
  obtain ⟨u0⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card V by omega)
  obtain ⟨v,_,hmin⟩ := Finset.exists_min_image Finset.univ G.degree ⟨u0,Finset.mem_univ u0⟩
  let d := G.degree v
  let b := Gᶜ.degree v
  have colors : d+b=Fintype.card V-1 := by
    change G.degree v+Gᶜ.degree v=Fintype.card V-1
    have h := G.degree_lt_card_verts v
    rw [SimpleGraph.degree_compl]
    omega
  have anchor : d*b≤(Fintype.card V-1)*D := degree_product_of_mixed_cap G D cap v
  have dense := Erdos77Saturated.dense_color (Fintype.card V-1) d b D (by omega) colors (major v) anchor high
  rw [show Fintype.card V-1+1=Fintype.card V by omega] at dense
  exact subset_shortfall_bound G d b D K L k _ colors (major v) (fun u => hmin u (Finset.mem_univ _))
    anchor dense cap (fun _ hu => (Finset.mem_filter.mp hu).2) positive radius avoid

/-- One orientation obeys all quantile inequalities at once. -/
theorem low_shortfall_rows_or_columns (D k : ℕ) (order : 301≤Fintype.card V)
    (high : 8*D<Fintype.card V-1) (cap : ∀ u v,mixedCount G u v≤D)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (∀ K L : ℕ, 1≤L → D+K≤L*(L-1) →
      17^k*(Finset.univ.filter (fun u => rowShortfall G D u≤K)).card≤20^k*(k*L)) ∨
    (∀ K L : ℕ, 1≤L → D+K≤L*(L-1) →
      17^k*(Finset.univ.filter (fun u => rowShortfall Gᶜ D u≤K)).card≤20^k*(k*L)) := by
  classical
  rcases uniform_majority G D cap (by omega) with r | b
  · exact Or.inl (dense_shortfall_count G D k order high cap red (fun u => (r u).le))
  · right
    apply dense_shortfall_count Gᶜ D k order high _ blue
    · intro u v
      simpa only [mixed_count_compl] using cap v u
    · intro u
      simpa only [SimpleGraph.compl_compl] using (b u).le

end Erdos77Overlap

#print axioms Erdos77Overlap.subset_shortfall_bound
#print axioms Erdos77Overlap.dense_shortfall_count
#print axioms Erdos77Overlap.low_shortfall_rows_or_columns
