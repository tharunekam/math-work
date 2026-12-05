import C4AnchorGraph

/-! The restricted second sphere in a graph with no triangles, squares, or pentagons. -/

namespace Erdos159Research

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Second step through u, with the center v deleted. -/
noncomputable def secondNeighborBranch (S : Finset V) (v u : V) : Finset V := by
  classical
  exact (neighborsInFinset G S u).erase v

/-- Union of the branches reached through a neighbor of v in S. -/
noncomputable def secondNeighborSphere (S : Finset V) (v : V) : Finset V := by
  classical
  exact (neighborsInFinset G S v).biUnion (secondNeighborBranch G S v)

@[simp] theorem mem_secondNeighborBranch {S : Finset V} {v u x : V} :
    x ∈ secondNeighborBranch G S v u ↔ x ≠ v ∧ x ∈ neighborsInFinset G S u := by
  classical
  simp only [secondNeighborBranch, Finset.mem_erase]

@[simp] theorem mem_secondNeighborSphere {S : Finset V} {v x : V} :
    x ∈ secondNeighborSphere G S v ↔
      ∃ u ∈ neighborsInFinset G S v, x ∈ secondNeighborBranch G S v u := by
  classical
  simp only [secondNeighborSphere, Finset.mem_biUnion]

theorem center_notMem_secondNeighborSphere (S : Finset V) (v : V) :
    v ∉ secondNeighborSphere G S v := by
  intro hv
  obtain ⟨u,_,hu⟩ := (mem_secondNeighborSphere G).mp hv
  exact ((mem_secondNeighborBranch G).mp hu).1 rfl

private theorem triangle_contra (h3 : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  exact h3 {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

theorem secondNeighborSphere_not_adj (S : Finset V) (v : V)
    (h3 : G.CliqueFree 3) {x : V} (hx : x ∈ secondNeighborSphere G S v) :
    ¬ G.Adj v x := by
  obtain ⟨u,hu,hxu⟩ := (mem_secondNeighborSphere G).mp hx
  have hvu := ((mem_neighborsInFinset G).mp hu).2
  have hux := ((mem_neighborsInFinset G).mp ((mem_secondNeighborBranch G).mp hxu).2).2
  exact fun hvx => triangle_contra G h3 hvu hvx hux

theorem secondNeighborBranches_pairwiseDisjoint (S : Finset V) (v : V)
    (h4 : ¬ (cycleGraph 4).IsContained G) :
    ((neighborsInFinset G S v : Finset V) : Set V).PairwiseDisjoint
      (secondNeighborBranch G S v) := by
  intro u hu w hw huw
  apply Finset.disjoint_left.mpr
  intro x hxu hxw
  have hu' := (mem_secondNeighborBranch G).mp hxu
  have hw' := (mem_secondNeighborBranch G).mp hxw
  have hvx : v ≠ x := fun heq => hu'.1 heq.symm
  exact huw (((not_cycleFour_contained_iff G).mp h4) hvx
    ((mem_neighborsInFinset G).mp hu).2
    ((mem_neighborsInFinset G).mp hu'.2).2.symm
    ((mem_neighborsInFinset G).mp hw).2
    ((mem_neighborsInFinset G).mp hw'.2).2.symm)

/-- Five successive edges and the five distinct nonadjacent pairs define an actual C₅ copy. -/
theorem cycleFive_contained_of_edges {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    (cycleGraph 5).IsContained G := by
  classical
  let f : Fin 5 → V := ![a,b,c,d,e]
  have hneab := hab.ne
  have hnebc := hbc.ne
  have hnecd := hcd.ne
  have hnede := hde.ne
  have hneea := hea.ne
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro i j hij
    have htable : ∀ i j : Fin 5, (cycleGraph 5).Adj i j →
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
        (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
        (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) := by decide
    rcases htable i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hab
    · exact hab.symm
    · exact hbc
    · exact hbc.symm
    · exact hcd
    · exact hcd.symm
    · exact hde
    · exact hde.symm
    · exact hea
    · exact hea.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

/-- In a triangle-free and pentagon-free graph the second sphere is independent. -/
theorem secondNeighborSphere_independent_of_no_triangle_pentagon (S : Finset V) (v : V)
    (h3 : G.CliqueFree 3) (h5 : ¬ (cycleGraph 5).IsContained G) :
    G.IsIndepSet (secondNeighborSphere G S v) := by
  intro x hx y hy _ hxy
  obtain ⟨u,hu,hxu⟩ := (mem_secondNeighborSphere G).mp hx
  obtain ⟨w,hw,hyw⟩ := (mem_secondNeighborSphere G).mp hy
  have hvu := ((mem_neighborsInFinset G).mp hu).2
  have hvw := ((mem_neighborsInFinset G).mp hw).2
  have hx' := (mem_secondNeighborBranch G).mp hxu
  have hy' := (mem_secondNeighborBranch G).mp hyw
  have hux := ((mem_neighborsInFinset G).mp hx'.2).2
  have hwy := ((mem_neighborsInFinset G).mp hy'.2).2
  have huw : u ≠ w := by
    intro heq
    exact triangle_contra G h3 hux (heq.symm ▸ hwy) hxy
  have huy : u ≠ y := by
    intro heq
    exact secondNeighborSphere_not_adj G S v h3 hy (heq ▸ hvu)
  have hxw : x ≠ w := by
    intro heq
    exact secondNeighborSphere_not_adj G S v h3 hx (heq.symm ▸ hvw)
  exact h5 (cycleFive_contained_of_edges G hvu hux hxy hwy.symm hvw.symm
    (fun heq => hx'.1 heq.symm) (fun heq => hy'.1 heq.symm) huy huw hxw)

/-- Independence in the common girth-at-least-six interface. -/
theorem secondNeighborSphere_independent (S : Finset V) (v : V)
    (h3 : G.CliqueFree 3) (_h4 : ¬ (cycleGraph 4).IsContained G)
    (h5 : ¬ (cycleGraph 5).IsContained G) :
    G.IsIndepSet (secondNeighborSphere G S v) :=
  secondNeighborSphere_independent_of_no_triangle_pentagon G S v h3 h5

end Erdos159Research
