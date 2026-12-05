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
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

lemma tetraFacet_one (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 1 = convexHull ℝ ({b 2, b 0, b 3} : Set E3) := by
  have h : (Finset.univ.erase (1 : Fin 4)) = {2,0,3} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

lemma tetraFacet_two (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 2 = convexHull ℝ ({b 0, b 1, b 3} : Set E3) := by
  have h : (Finset.univ.erase (2 : Fin 4)) = {0,1,3} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

lemma tetraFacet_three (b : AffineBasis (Fin 4) ℝ E3) :
    tetraFacet b 3 = convexHull ℝ ({b 0, b 1, b 2} : Set E3) := by
  have h : (Finset.univ.erase (3 : Fin 4)) = {0,1,2} := by decide
  simp [tetraFacet, vertexHull, h, Set.image_insert_eq]

private lemma rotate_three_set {α : Type*} (a b c : α) :
    ({b, c, a} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem disjoint_four (I : Fin 4 → Set E2)
    (h₃₀ : Disjoint (I 3) (I 0)) (h₃₁ : Disjoint (I 3) (I 1))
    (h₃₂ : Disjoint (I 3) (I 2)) (h₂₁ : Disjoint (I 2) (I 1))
    (h₀₂ : Disjoint (I 0) (I 2)) (h₁₀ : Disjoint (I 1) (I 0)) :
    ∀ i j, i ≠ j → Disjoint (I i) (I j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | assumption
    | apply Disjoint.symm; assumption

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
  have h120 : ({b 1,b 2,b 0} : Set E3) = {b 0,b 1,b 2} :=
    rotate_three_set (b 0) (b 1) (b 2)
  have h201 : ({b 2,b 0,b 1} : Set E3) = {b 0,b 1,b 2} :=
    (rotate_three_set (b 2) (b 0) (b 1)).symm
  have h031 : ({b 0,b 3,b 1} : Set E3) = {b 0,b 1,b 3} :=
    congrArg (insert (b 0)) (Set.pair_comm (b 3) (b 1))
  have h023 : ({b 0,b 2,b 3} : Set E3) = {b 2,b 0,b 3} :=
    Set.insert_comm _ _ _
  have h132 : ({b 1,b 3,b 2} : Set E3) = {b 1,b 2,b 3} :=
    congrArg (insert (b 1)) (Set.pair_comm (b 3) (b 2))
  have h103 : ({b 1,b 0,b 3} : Set E3) = {b 0,b 1,b 3} :=
    Set.insert_comm _ _ _
  have h230 : ({b 2,b 3,b 0} : Set E3) = {b 2,b 0,b 3} :=
    congrArg (insert (b 2)) (Set.pair_comm (b 3) (b 0))
  have h213 : ({b 2,b 1,b 3} : Set E3) = {b 1,b 2,b 3} :=
    Set.insert_comm _ _ _
  have hbase' : FacetIsometry base (b 1) (b 2) (b 0) := by
    simpa only [FacetIsometry, h120] using hbase
  have hbase'' : FacetIsometry base (b 2) (b 0) (b 1) := by
    simpa only [FacetIsometry, h201] using hbase
  have image0 : I 0 = bc.map '' intrinsicInterior ℝ (convexHull ℝ ({b 1,b 2,b 3} : Set E3)) := by
    change bc.map '' intrinsicInterior ℝ (tetraFacet b 0) = _
    rw [tetraFacet_zero]
  have image1 : I 1 = ca.map '' intrinsicInterior ℝ (convexHull ℝ ({b 2,b 0,b 3} : Set E3)) := by
    change ca.map '' intrinsicInterior ℝ (tetraFacet b 1) = _
    rw [tetraFacet_one]
  have image2 : I 2 = ab.map '' intrinsicInterior ℝ (convexHull ℝ ({b 0,b 1,b 3} : Set E3)) := by
    change ab.map '' intrinsicInterior ℝ (tetraFacet b 2) = _
    rw [tetraFacet_two]
  have image3 : I 3 = base '' intrinsicInterior ℝ (convexHull ℝ ({b 0,b 1,b 2} : Set E3)) := by
    change base '' intrinsicInterior ℝ (tetraFacet b 3) = _
    rw [tetraFacet_three]
  have h₃₀ : Disjoint (I 3) (I 0) := by
    rw [image3, image0]
    simpa only [h120] using bc.disjoint_base harea'
  have h₃₁ : Disjoint (I 3) (I 1) := by
    rw [image3, image1]
    simpa only [h201] using ca.disjoint_base harea''
  have h₃₂ : Disjoint (I 3) (I 2) := by
    rw [image3, image2]
    exact ab.disjoint_base harea
  have h₂₁ : Disjoint (I 2) (I 1) := by
    rw [image2, image1]
    simpa only [h031, h023] using ab.disjoint_at_vertex ca hbase harea
  have h₀₂ : Disjoint (I 0) (I 2) := by
    rw [image0, image2]
    simpa only [h132, h103] using bc.disjoint_at_vertex ab hbase' harea'
  have h₁₀ : Disjoint (I 1) (I 0) := by
    rw [image1, image0]
    simpa only [h230, h213] using ca.disjoint_at_vertex bc hbase'' harea''
  exact disjoint_four I h₃₀ h₃₁ h₃₂ h₂₁ h₀₂ h₁₀

end DurerFleet
