import CyclicSides
import FacetClassification

namespace DurerFleet

open Set
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- The four affine maps, indexed by the omitted tetrahedral vertex. -/
def netMap (bc ca ab base : E3 →ᵃ[ℝ] E2) : Fin 4 → E3 →ᵃ[ℝ] E2 := ![bc, ca, ab, base]

lemma tetraFacet_zero (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 0 = convexHull ℝ ({b 1, b 2, b 3} : Set E3) := by
  have h : (Finset.univ.erase (0 : Fin 4)) = {1,2,3} := by decide
  simp [tetraFacet, vertexHull, h]

lemma tetraFacet_one (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 1 = convexHull ℝ ({b 2, b 0, b 3} : Set E3) := by
  have h : (Finset.univ.erase (1 : Fin 4)) = {2,0,3} := by decide
  simp [tetraFacet, vertexHull, h]

lemma tetraFacet_two (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 2 = convexHull ℝ ({b 0, b 1, b 3} : Set E3) := by
  have h : (Finset.univ.erase (2 : Fin 4)) = {0,1,3} := by decide
  simp [tetraFacet, vertexHull, h]

lemma tetraFacet_three (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 3 = convexHull ℝ ({b 0, b 1, b 2} : Set E3) := by
  have h : (Finset.univ.erase (3 : Fin 4)) = {0,1,2} := by decide
  simp [tetraFacet, vertexHull, h]

/-- All six unordered pairs of unfolded tetrahedral facets have disjoint relative interiors. -/
theorem netMap_disjoint (b : AffineBasis (Fin 4) ℝ E3) (base : E3 →ᵃ[ℝ] E2)
    (hbase : FacetIsometry base (b 0) (b 1) (b 2))
    (harea : 0 < area (base (b 0)) (base (b 1)) (base (b 2)))
    (ab : SidePlacement base (b 0) (b 1) (b 3))
    (bc : SidePlacement base (b 1) (b 2) (b 3))
    (ca : SidePlacement base (b 2) (b 0) (b 3)) :
    ∀ i j : Fin 4, i ≠ j →
      Disjoint (netMap bc.map ca.map ab.map base i '' intrinsicInterior ℝ (tetraFacet b i))
        (netMap bc.map ca.map ab.map base j '' intrinsicInterior ℝ (tetraFacet b j)) := by
  let I (i : Fin 4) := netMap bc.map ca.map ab.map base i '' intrinsicInterior ℝ (tetraFacet b i)
  have harea' : 0 < area (base (b 1)) (base (b 2)) (base (b 0)) := by
    rw [area_rotate]; exact harea
  have harea'' : 0 < area (base (b 2)) (base (b 0)) (base (b 1)) := by
    rw [area_rotate]; exact harea'
  have hbase' : FacetIsometry base (b 1) (b 2) (b 0) := by
    simpa only [FacetIsometry, Set.insert_comm, Set.pair_comm] using hbase
  have hbase'' : FacetIsometry base (b 2) (b 0) (b 1) := by
    simpa only [FacetIsometry, Set.insert_comm, Set.pair_comm] using hbase
  have h₃₀ : Disjoint (I 3) (I 0) := by
    simpa [I, netMap, tetraFacet_zero, tetraFacet_three, Set.insert_comm, Set.pair_comm]
      using bc.disjoint_base harea'
  have h₃₁ : Disjoint (I 3) (I 1) := by
    simpa [I, netMap, tetraFacet_one, tetraFacet_three, Set.insert_comm, Set.pair_comm]
      using ca.disjoint_base harea''
  have h₃₂ : Disjoint (I 3) (I 2) := by
    simpa [I, netMap, tetraFacet_two, tetraFacet_three, Set.insert_comm, Set.pair_comm]
      using ab.disjoint_base harea
  have h₂₁ : Disjoint (I 2) (I 1) := by
    simpa [I, netMap, tetraFacet_two, tetraFacet_one, Set.insert_comm, Set.pair_comm]
      using ab.disjoint_at_vertex ca hbase harea
  have h₀₂ : Disjoint (I 0) (I 2) := by
    simpa [I, netMap, tetraFacet_zero, tetraFacet_two, Set.insert_comm, Set.pair_comm]
      using bc.disjoint_at_vertex ab hbase' harea'
  have h₁₀ : Disjoint (I 1) (I 0) := by
    simpa [I, netMap, tetraFacet_one, tetraFacet_zero, Set.insert_comm, Set.pair_comm]
      using ca.disjoint_at_vertex bc hbase'' harea''
  intro i j hij
  change Disjoint (I i) (I j)
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | assumption
    | apply Disjoint.symm; assumption

end DurerFleet
