import TriangleCount
import TriangleDetour

namespace Erdos64C8

open SimpleGraph

/-- The vertices of the triangle intersection graph are actual three-cliques of G. -/
abbrev TriangleNode {V : Type*} (G : SimpleGraph V) :=
  {s : Finset V // G.IsNClique 3 s}

/-- Two distinct triangle nodes are adjacent precisely when they have a common vertex. -/
def triangleIntersectionGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (TriangleNode G) where
  Adj s t := s ≠ t ∧ ∃ v, v ∈ s.val ∧ v ∈ t.val
  symm := ⟨fun _ _ ⟨ne, v, hs, ht⟩ => ⟨ne.symm, v, ht, hs⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a square-free graph a pair of vertices cannot belong to two different triangles. -/
theorem triangle_eq_of_shared_pair {V : Type*} {G : SimpleGraph V}
    (noFour : ¬ cycleGraph 4 ⊑ G) {s t : TriangleNode G} {u v : V}
    (hu : u ∈ s.val) (hv : v ∈ s.val) (ku : u ∈ t.val) (kv : v ∈ t.val)
    (different : u ≠ v) : s = t := by
  classical
  obtain ⟨c, uc, vc, sc⟩ := thirdOfTriangle s.property hu hv different
  obtain ⟨d, ud, vd, td⟩ := thirdOfTriangle t.property ku kv different
  have eq : c = d := by
    by_contra ne
    exact noFour (OMA.R_Erdos64_erdos_64_R4.square_of_four uc vc.symm vd ud.symm different ne)
  exact Subtype.ext (by rw [sc, td, eq])

/-- An edge of the intersection graph has one well-defined intersection vertex. -/
theorem intersection_vertex {V : Type*} {G : SimpleGraph V}
    (noFour : ¬ cycleGraph 4 ⊑ G) {s t : TriangleNode G}
    (edge : (triangleIntersectionGraph G).Adj s t) :
    ∃! v, v ∈ s.val ∧ v ∈ t.val := by
  obtain ⟨ne, u, us, ut⟩ := edge
  refine ⟨u, ⟨us, ut⟩, ?_⟩
  intro v hv
  by_contra diff
  exact ne (triangle_eq_of_shared_pair noFour hv.1 us hv.2 ut diff)

/-- A triangle on two endpoints extends a recorded triangle path by one step. -/
theorem prepend_triangle {V : Type*} {G : SimpleGraph V} {s : TriangleNode G}
    {n : ℕ} {u v w : V} {full : List V} (hu : u ∈ s.val) (hv : v ∈ s.val)
    (different : u ≠ v) (rest : TrianglePath G.Adj n v w full) :
    ∃ via ∈ s.val, via ≠ u ∧ via ≠ v ∧ TrianglePath G.Adj (n + 1) u w (u :: via :: full) := by
  classical
  obtain ⟨via, leftEdge, rightEdge, shape⟩ := thirdOfTriangle s.property hu hv different
  exact ⟨via, by rw [shape]; simp, leftEdge.ne.symm, rightEdge.ne.symm,
    .step rest (s.property.isClique hu hv different) leftEdge rightEdge.symm⟩

/-- An uncovered edge is an edge with no triangle through it. -/
def UncoveredEdge {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ ∃ a, G.Adj u a ∧ G.Adj v a

/-- Two disjoint triangles can be joined by at most one uncovered edge. -/
theorem uncovered_edge_unique {V : Type*} {G : SimpleGraph V}
    (noFour : ¬ cycleGraph 4 ⊑ G) {s t : TriangleNode G} (apart : Disjoint s.val t.val)
    {u u' v v' : V} (us : u ∈ s.val) (us' : u' ∈ s.val)
    (vt : v ∈ t.val) (vt' : v' ∈ t.val) (e : UncoveredEdge G u v)
    (f : UncoveredEdge G u' v') : u = u' ∧ v = v' := by
  by_cases leftEq : u = u'
  · subst u'
    refine ⟨rfl, ?_⟩
    by_contra rightNe
    exact e.2 ⟨v', f.1, t.property.isClique vt vt' rightNe⟩
  by_cases rightEq : v = v'
  · subst v'
    exact False.elim (e.2 ⟨u', s.property.isClique us us' leftEq, f.1.symm⟩)
  have separate {a b : V} (ha : a ∈ s.val) (hb : b ∈ t.val) : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp apart ha hb
  exact False.elim (noFour (OMA.R_Erdos64_erdos_64_R4.square_of_four
    e.1 (t.property.isClique vt vt' rightEq) f.1.symm (s.property.isClique us us' leftEq).symm
    (separate us vt') (separate us' vt).symm))

end Erdos64C8
