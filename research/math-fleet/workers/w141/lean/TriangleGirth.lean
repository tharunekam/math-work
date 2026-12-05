import TriangleIncidences

namespace Erdos64C8

open Finset SimpleGraph

/-- Three pairwise intersecting triangles of a square-free graph have a common
vertex. Three distinct intersection points would themselves form a triangle,
sharing an edge with each of the original triangles. -/
theorem common_vertex_of_triangle_cycle {V : Type*} {G : SimpleGraph V}
    (noFour : ¬ cycleGraph 4 ⊑ G) {a b c : TriangleNode G}
    (ab : (triangleIntersectionGraph G).Adj a b)
    (bc : (triangleIntersectionGraph G).Adj b c)
    (ca : (triangleIntersectionGraph G).Adj c a) :
    ∃ x, x ∈ a.val ∧ x ∈ b.val ∧ x ∈ c.val := by
  classical
  obtain ⟨anb, x, xa, xb⟩ := ab
  obtain ⟨_, y, yb, yc⟩ := bc
  obtain ⟨_, z, zc, za⟩ := ca
  by_cases hxy : x = y
  · subst y
    exact ⟨x, xa, xb, yc⟩
  by_cases hxz : x = z
  · subst z
    exact ⟨x, xa, xb, zc⟩
  by_cases hyz : y = z
  · subst z
    exact ⟨y, za, yb, yc⟩
  let t : TriangleNode G := ⟨{x, y, z}, is3Clique_triple_iff.mpr
    ⟨b.property.isClique xb yb hxy, a.property.isClique xa za hxz, c.property.isClique yc zc hyz⟩⟩
  have tx : x ∈ t.val := by simp [t]
  have ty : y ∈ t.val := by simp [t]
  have tz : z ∈ t.val := by simp [t]
  have ta := triangle_eq_of_shared_pair noFour tx tz xa za hxz
  have tb := triangle_eq_of_shared_pair noFour tx ty xb yb hxy
  exact (anb (ta.symm.trans tb)).elim

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At degree at most four the three disjoint neighbor pairs required by three
distinct triangles cannot all be present. -/
theorem no_three_triangles_at (noFour : ¬ cycleGraph 4 ⊑ G)
    {v : V} (deg : G.degree v ≤ 4) {a b c : TriangleNode G}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (va : v ∈ a.val) (vb : v ∈ b.val) (vc : v ∈ c.val) : False := by
  classical
  have many : (trianglesAt ({a, b, c} : Finset (TriangleNode G)) v).card = 3 := by
    have same : trianglesAt ({a, b, c} : Finset (TriangleNode G)) v = {a, b, c} := by
      ext t
      rw [mem_trianglesAt]
      constructor
      · exact And.left
      · intro ht
        refine ⟨ht, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
    rw [same]
    simp [ab, ac, bc]
  have bound := triangle_pair_capacity G noFour ({a, b, c} : Finset (TriangleNode G)) v
  rw [many] at bound
  omega

theorem no_triangle_in_intersection_graph (noFour : ¬ cycleGraph 4 ⊑ G)
    (deg : ∀ v, G.degree v ≤ 4) {a b c : TriangleNode G}
    (ab : (triangleIntersectionGraph G).Adj a b)
    (bc : (triangleIntersectionGraph G).Adj b c)
    (ca : (triangleIntersectionGraph G).Adj c a) : False := by
  obtain ⟨x, xa, xb, xc⟩ := common_vertex_of_triangle_cycle noFour ab bc ca
  exact no_three_triangles_at noFour (deg x) ab.1 ca.1.symm bc.1 xa xb xc

/-- A square among four distinct triangle nodes would give a square on their
successive intersection vertices in the original graph. -/
theorem no_square_in_intersection_graph (noFour : ¬ cycleGraph 4 ⊑ G)
    (deg : ∀ v, G.degree v ≤ 4) {a b c d : TriangleNode G}
    (ab : (triangleIntersectionGraph G).Adj a b) (bc : (triangleIntersectionGraph G).Adj b c)
    (cd : (triangleIntersectionGraph G).Adj c d) (da : (triangleIntersectionGraph G).Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  obtain ⟨anb, p, pa, pb⟩ := ab
  obtain ⟨bnc, q, qb, qc⟩ := bc
  obtain ⟨cnd, r, rc, rd⟩ := cd
  obtain ⟨dna, s, sd, sa⟩ := da
  have tripleABC (x : V) := no_three_triangles_at noFour (deg x) anb ac bnc
  have tripleBCD (x : V) := no_three_triangles_at noFour (deg x) bnc bd cnd
  have tripleCDA (x : V) := no_three_triangles_at noFour (deg x) cnd ac.symm dna
  have tripleDAB (x : V) := no_three_triangles_at noFour (deg x) dna bd.symm anb
  have pq : p ≠ q := fun h => tripleABC p pa pb (h.symm ▸ qc)
  have qr : q ≠ r := fun h => tripleBCD q qb qc (h.symm ▸ rd)
  have rs : r ≠ s := fun h => tripleCDA r rc rd (h.symm ▸ sa)
  have sp : s ≠ p := fun h => tripleDAB s sd sa (h.symm ▸ pb)
  have pr : p ≠ r := fun h => tripleABC p pa pb (h.symm ▸ rc)
  have qs : q ≠ s := fun h => tripleBCD q qb qc (h.symm ▸ sd)
  exact noFour (OMA.R_Erdos64_erdos_64_R4.square_of_four
    (b.property.isClique pb qb pq) (c.property.isClique qc rc qr)
    (d.property.isClique rd sd rs) (a.property.isClique sa pa sp) pr qs)

end Erdos64C8
