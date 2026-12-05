import TriangleIntersection
import Mathlib

namespace Erdos64C8

open SimpleGraph Finset

/-- The members of an explicit family of triangles containing a given vertex. -/
noncomputable def trianglesAt {V : Type*} {G : SimpleGraph V}
    (nodes : Finset (TriangleNode G)) (v : V) : Finset (TriangleNode G) := by
  classical
  exact nodes.filter fun t => v ∈ t.val

@[simp] theorem mem_trianglesAt {V : Type*} {G : SimpleGraph V}
    {nodes : Finset (TriangleNode G)} {v : V} {t : TriangleNode G} :
    t ∈ trianglesAt nodes v ↔ t ∈ nodes ∧ v ∈ t.val := by
  classical
  simp [trianglesAt]

/-- Every triangle through v accounts for two distinct neighbors. The pairs
from different triangles are disjoint by square-freeness. -/
theorem triangle_pair_capacity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (noFour : ¬ cycleGraph 4 ⊑ G)
    (nodes : Finset (TriangleNode G)) (v : V) :
    (trianglesAt nodes v).card * 2 ≤ G.degree v := by
  classical
  let around := trianglesAt nodes v
  let pair (t : TriangleNode G) := t.val.erase v
  have incident {t} (ht : t ∈ around) : v ∈ t.val := (mem_trianglesAt.mp ht).2
  have pairSize (t) (ht : t ∈ around) : (pair t).card = 2 := by
    rw [show pair t = t.val.erase v from rfl, Finset.card_erase_of_mem (incident ht),
      t.property.card_eq]
  have separate : ∀ s ∈ around, ∀ t ∈ around, s ≠ t → Disjoint (pair s) (pair t) := by
    intro s hs t ht ne
    rw [Finset.disjoint_left]
    intro u hus hut
    obtain ⟨uv, us⟩ := Finset.mem_erase.mp hus
    exact ne (triangle_eq_of_shared_pair noFour us (incident hs)
      (Finset.mem_erase.mp hut).2 (incident ht) uv)
  have subset : around.biUnion pair ⊆ G.neighborFinset v := by
    intro u hu
    obtain ⟨t, ht, member⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨uv, ut⟩ := Finset.mem_erase.mp member
    exact (G.mem_neighborFinset v u).mpr (t.property.isClique (incident ht) ut uv.symm)
  have bound := Finset.card_le_card subset
  rw [Finset.card_biUnion separate, Finset.sum_congr rfl (fun t ht => pairSize t ht),
    Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree] at bound
  exact bound

/-- Count memberships of vertices in triangles in the two possible orders. -/
theorem triangle_incidence_count {V : Type*} {G : SimpleGraph V}
    (nodes : Finset (TriangleNode G)) (vertices : Finset V)
    (inside : ∀ t ∈ nodes, t.val ⊆ vertices) :
    (∑ v ∈ vertices, (trianglesAt nodes v).card) = 3 * nodes.card := by
  classical
  calc
    (∑ v ∈ vertices, (trianglesAt nodes v).card) =
        ∑ v ∈ vertices, ∑ t ∈ nodes, if v ∈ t.val then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          simp only [trianglesAt, Finset.card_filter]
    _ = ∑ t ∈ nodes, ∑ v ∈ vertices, if v ∈ t.val then 1 else 0 := Finset.sum_comm
    _ = ∑ _t ∈ nodes, 3 := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [← Finset.card_filter]
          have exactSet : vertices.filter (fun v => v ∈ t.val) = t.val := by
            ext v
            simp only [Finset.mem_filter]
            exact ⟨And.right, fun hv => ⟨inside t ht hv, hv⟩⟩
          rw [exactSet, t.property.card_eq]
    _ = 3 * nodes.card := by simp [Nat.mul_comm]

/-- In a covered quartic graph, the private-vertex count is precisely the
defect in the double incidence count: 3T+s=2n. -/
theorem private_triangle_count {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nodes : Finset (TriangleNode G)) (vertices : Finset V)
    (inside : ∀ t ∈ nodes, t.val ⊆ vertices)
    (covered : ∀ v ∈ vertices, 1 ≤ (trianglesAt nodes v).card)
    (four : ∀ v ∈ vertices, G.degree v = 4) (noFour : ¬ cycleGraph 4 ⊑ G) :
    3 * nodes.card + (vertices.filter (fun v => (trianglesAt nodes v).card = 1)).card =
      2 * vertices.card := by
  classical
  rw [← triangle_incidence_count nodes vertices inside, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _v ∈ vertices, 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      have low := covered v hv
      have high := triangle_pair_capacity G noFour nodes v
      rw [four v hv] at high
      split <;> omega
    _ = 2 * vertices.card := by simp [Nat.mul_comm]

end Erdos64C8
