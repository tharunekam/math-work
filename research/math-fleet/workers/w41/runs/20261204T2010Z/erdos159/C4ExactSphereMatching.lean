import C4PentagonSphereGeometry

/-! In a graph with neither a four-cycle nor a five-cycle, the subgraph induced
by exact distance-two vertices in a restricted sphere has maximum degree one. -/

namespace Erdos159Research

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- The restricted second sphere after removing vertices adjacent to the center. -/
noncomputable def exactSecondNeighborSphere (S : Finset V) (v : V) : Finset V := by
  classical
  exact (secondNeighborSphere G S v).filter (fun x => ¬ G.Adj v x)

@[simp] theorem mem_exactSecondNeighborSphere {S : Finset V} {v x : V} :
    x ∈ exactSecondNeighborSphere G S v ↔ x ∈ secondNeighborSphere G S v ∧ ¬ G.Adj v x := by
  classical
  simp only [exactSecondNeighborSphere, Finset.mem_filter]

theorem exactSecondNeighborSphere_subset (S : Finset V) (v : V) :
    exactSecondNeighborSphere G S v ⊆ S := by
  intro x hx
  obtain ⟨u,_,hxu⟩ := (mem_secondNeighborSphere G).mp ((mem_exactSecondNeighborSphere G).mp hx).1
  exact ((mem_neighborsInFinset G).mp ((mem_secondNeighborBranch G).mp hxu).2).1

/-- Every exact second neighbor has a unique parent in the first sphere. -/
theorem exactSecondNeighborSphere_unique_parent (S : Finset V) (v : V)
    (h4 : ¬ (cycleGraph 4).IsContained G) {x : V} (hx : x ∈ exactSecondNeighborSphere G S v) :
    ∃! u, u ∈ neighborsInFinset G S v ∧ x ∈ secondNeighborBranch G S v u := by
  obtain ⟨u,hu,hxu⟩ := (mem_secondNeighborSphere G).mp ((mem_exactSecondNeighborSphere G).mp hx).1
  refine ⟨u,⟨hu,hxu⟩,?_⟩
  intro w hw
  by_contra hwu
  have hd := secondNeighborBranches_pairwiseDisjoint G S v h4 hw.1 hu hwu
  exact Finset.disjoint_left.mp hd hw.2 hxu

/-- An edge joining different branches of the exact second sphere would close a pentagon. -/
theorem exactSecondNeighborSphere_edge_same_parent (S : Finset V) (v : V)
    (h5 : ¬ (cycleGraph 5).IsContained G)
    {x y u w : V} (hx : x ∈ exactSecondNeighborSphere G S v)
    (hy : y ∈ exactSecondNeighborSphere G S v) (hxy : G.Adj x y)
    (hu : u ∈ neighborsInFinset G S v) (hw : w ∈ neighborsInFinset G S v)
    (hxu : x ∈ secondNeighborBranch G S v u) (hyw : y ∈ secondNeighborBranch G S v w) :
    u = w := by
  by_contra huw
  have hvu := ((mem_neighborsInFinset G).mp hu).2
  have hvw := ((mem_neighborsInFinset G).mp hw).2
  have hxu' := (mem_secondNeighborBranch G).mp hxu
  have hyw' := (mem_secondNeighborBranch G).mp hyw
  have hux := ((mem_neighborsInFinset G).mp hxu'.2).2
  have hwy := ((mem_neighborsInFinset G).mp hyw'.2).2
  have hnvx := ((mem_exactSecondNeighborSphere G).mp hx).2
  have hnvy := ((mem_exactSecondNeighborSphere G).mp hy).2
  have huy : u ≠ y := fun heq => hnvy (heq ▸ hvu)
  have hxw : x ≠ w := fun heq => hnvx (heq.symm ▸ hvw)
  exact h5 (cycleFive_contained_of_edges G hvu hux hxy hwy.symm hvw.symm
    (fun heq => hxu'.1 heq.symm) (fun heq => hyw'.1 heq.symm) huy huw hxw)

/-- At most one neighbor of x lies in any subset of the exact second sphere. -/
theorem exactSecondNeighborSphere_degree_le_one (S : Finset V) (v : V)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h5 : ¬ (cycleGraph 5).IsContained G)
    {T : Finset V} (hT : T ⊆ exactSecondNeighborSphere G S v)
    {x : V} (hx : x ∈ exactSecondNeighborSphere G S v) :
    (neighborsInFinset G T x).card ≤ 1 := by
  obtain ⟨u,hu,_⟩ := exactSecondNeighborSphere_unique_parent G S v h4 hx
  have hux : u ≠ x := fun heq => ((mem_exactSecondNeighborSphere G).mp hx).2
    (heq ▸ ((mem_neighborsInFinset G).mp hu.1).2)
  have hadju : ∀ y ∈ neighborsInFinset G T x, G.Adj u y := by
    intro y hy
    have hy' := (mem_neighborsInFinset G).mp hy
    obtain ⟨w,hw,_⟩ := exactSecondNeighborSphere_unique_parent G S v h4 (hT hy'.1)
    have huw := exactSecondNeighborSphere_edge_same_parent G S v h5 hx (hT hy'.1)
      hy'.2 hu.1 hw.1 hu.2 hw.2
    have hwy := ((mem_neighborsInFinset G).mp ((mem_secondNeighborBranch G).mp hw.2).2).2
    exact huw.symm ▸ hwy
  apply Finset.card_le_one.mpr
  intro y hy z hz
  exact ((not_cycleFour_contained_iff G).mp h4) hux (hadju y hy)
    ((mem_neighborsInFinset G).mp hy).2 (hadju z hz) ((mem_neighborsInFinset G).mp hz).2

end Erdos159Research
