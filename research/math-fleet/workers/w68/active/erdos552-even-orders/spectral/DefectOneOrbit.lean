import DefectOneEdgeParity

/-! Quotient a defect-one graph by the unordered pairs of its partner
involution. The finite quotient vertices are the actual two-element
subsets. Projection is one-to-one on each open neighborhood. -/

namespace W68DefectOneOrbit

open SimpleGraph Finset W68DefectOnePartner

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Orbit (T : V → V) :=
  ↥((univ : Finset V).image (fun x => ({x, T x} : Finset V)))

def project (T : V → V) (x : V) : Orbit T :=
  ⟨{x, T x}, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩

theorem project_surjective (T : V → V) : Function.Surjective (project T) := by
  rintro ⟨X, hX⟩
  obtain ⟨x, _, hx⟩ := mem_image.mp hX
  exact ⟨x, Subtype.ext hx⟩

theorem project_partner (T : V → V) (invol : Function.Involutive T) (x : V) :
    project T (T x) = project T x := by
  apply Subtype.ext
  change ({T x, T (T x)} : Finset V) = {x, T x}
  ext y
  simp [invol x, or_comm]

theorem project_eq_iff (T : V → V) (invol : Function.Involutive T) (x y : V) :
    project T x = project T y ↔ x = y ∨ x = T y := by
  constructor
  · intro eq
    have mem : x ∈ (project T x).val := by simp [project]
    rw [eq] at mem
    simpa [project] using mem
  · rintro (rfl | rfl)
    · rfl
    · exact project_partner T invol y

variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : G ≃g G)

def graph : SimpleGraph (Orbit T) := G.map (project T)

noncomputable instance graphDecidable : DecidableRel (graph G T).Adj := Classical.decRel _

/-- Edges project to edges because the original graph has no internal
edge in any partner pair. -/
theorem project_edge (invol : Function.Involutive T) (no_internal : ∀ v, ¬ G.Adj v (T v))
    {x y : V} (edge : G.Adj x y) : (graph G T).Adj (project T x) (project T y) := by
  apply SimpleGraph.map_adj_apply' edge
  intro eq
  rcases (project_eq_iff T invol x y).mp eq with h | h
  · exact edge.ne h
  · exact no_internal y (h ▸ edge.symm)

/-- Any neighbor of an orbit lifts to a neighbor of either specified point
in that orbit. -/
theorem lift_neighbor (invol : Function.Involutive T) {x : V} {Y : Orbit T}
    (h : (graph G T).Adj (project T x) Y) :
    ∃ y : V, G.Adj x y ∧ project T y = Y := by
  obtain ⟨_, a, b, hab, ha, hb⟩ := h
  rcases (project_eq_iff T invol a x).mp ha with he | he
  · exact ⟨b, he ▸ hab, hb⟩
  · have edge : G.Adj (T a) (T b) := T.map_adj_iff.mpr hab
    rw [he, invol] at edge
    exact ⟨T b, edge, (project_partner T invol b).trans hb⟩

theorem no_common_partner
    (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v) (v : V) :
    G.commonNeighbors v (T v) = ∅ :=
  ((leave v (T v)).mpr rfl).2

theorem injective_on_neighbors (invol : Function.Involutive T)
    (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v)
    {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z)
    (eq : project T y = project T z) : y = z := by
  rcases (project_eq_iff T invol y z).mp eq with h | h
  · exact h
  · have mem : x ∈ G.commonNeighbors z (T z) := ⟨hz.symm, h ▸ hy.symm⟩
    rw [no_common_partner G T leave z] at mem
    exact mem.elim

theorem regular_quotient {k : ℕ} (reg : G.IsRegularOfDegree k)
    (invol : Function.Involutive T)
    (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v)
    (no_internal : ∀ v, ¬ G.Adj v (T v)) : (graph G T).IsRegularOfDegree k := by
  classical
  intro X
  obtain ⟨x, rfl⟩ := project_surjective T X
  have hs : (graph G T).neighborFinset (project T x) = (G.neighborFinset x).image (project T) := by
    ext Y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨y, hy, eq⟩ := lift_neighbor G T invol h
      exact ⟨y, (G.mem_neighborFinset x y).mpr hy, eq⟩
    · rintro ⟨y, hy, rfl⟩
      exact project_edge G T invol no_internal ((G.mem_neighborFinset x y).mp hy)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hs, Finset.card_image_of_injOn
    (fun y hy z hz => injective_on_neighbors G T invol leave
      ((G.mem_neighborFinset x y).mp hy) ((G.mem_neighborFinset x z).mp hz)),
    G.card_neighborFinset_eq_degree, reg x]

/-- Every pair of vertices in different orbits has exactly one two-step
intermediary in the original graph. -/
theorem unique_intermediary (free : ¬ (cycleGraph 4).IsContained G)
    (invol : Function.Involutive T)
    (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v)
    {x y : V} (different : project T x ≠ project T y) :
    ∃! a : V, G.Adj x a ∧ G.Adj y a := by
  have xy : x ≠ y := fun h => different (congrArg (project T) h)
  have reachable : (G.commonNeighbors x y).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro empty
    have py : y = T x := (leave x y).mp ⟨xy, empty⟩
    exact different ((project_eq_iff T invol y x).mpr (Or.inr py)).symm
  obtain ⟨a, ha⟩ := reachable
  exact ⟨a, ha, fun b hb => W18Counting.common_neighbor_unique G free xy hb.1 hb.2 ha.1 ha.2⟩

theorem quotient_codegree_two (free : ¬ (cycleGraph 4).IsContained G)
    (invol : Function.Involutive T)
    (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v)
    (no_internal : ∀ v, ¬ G.Adj v (T v)) (X Y : Orbit T) (different : X ≠ Y) :
    Fintype.card ((graph G T).commonNeighbors X Y) = 2 := by
  classical
  obtain ⟨x, rfl⟩ := project_surjective T X
  obtain ⟨y, rfl⟩ := project_surjective T Y
  have different' : project T x ≠ project T (T y) := by rwa [project_partner T invol]
  obtain ⟨a, ha, ua⟩ := unique_intermediary G T free invol leave different
  obtain ⟨b, hb, ub⟩ := unique_intermediary G T free invol leave different'
  have distinct : project T a ≠ project T b := by
    intro equal
    have ab := injective_on_neighbors G T invol leave ha.1 hb.1 equal
    have together : a ∈ G.commonNeighbors y (T y) := ⟨ha.2, ab.symm ▸ hb.2⟩
    rw [no_common_partner G T leave y] at together
    exact together
  have exact_set : ((graph G T).commonNeighbors (project T x) (project T y)).toFinset =
      {project T a, project T b} := by
    ext Z
    rw [Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨n, xn, zn⟩ := lift_neighbor G T invol h.1
      have adj : (graph G T).Adj (project T n) (project T y) := zn.symm ▸ h.2.symm
      obtain ⟨m, nm, ym⟩ := lift_neighbor G T invol adj
      rcases (project_eq_iff T invol m y).mp ym with my | my
      · exact Or.inl (zn.symm.trans (congrArg (project T) (ua n ⟨xn, my ▸ nm.symm⟩)))
      · exact Or.inr (zn.symm.trans (congrArg (project T) (ub n ⟨xn, my ▸ nm.symm⟩)))
    · rintro (rfl | rfl)
      · exact ⟨project_edge G T invol no_internal ha.1, project_edge G T invol no_internal ha.2⟩
      · refine ⟨project_edge G T invol no_internal hb.1, ?_⟩
        simpa only [project_partner T invol y] using project_edge G T invol no_internal hb.2
  rw [← Set.toFinset_card, exact_set, Finset.card_pair distinct]

/-- For even degree the orbit graph retains its degree and has two common
neighbors for each distinct pair of quotient vertices. -/
theorem even_quotient {k : ℕ} (reg : G.IsRegularOfDegree k)
    (free : ¬ (cycleGraph 4).IsContained G) (even : Even k)
    (invol : Function.Involutive T)
    (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v) :
    (graph G T).IsRegularOfDegree k ∧
    ∀ X Y : Orbit T, X ≠ Y → Fintype.card ((graph G T).commonNeighbors X Y) = 2 := by
  have no_internal (v : V) : ¬ G.Adj v (T v) := by
    intro h
    exact (Nat.not_odd_iff_even.mpr even) ((partner_edge_iff_odd G reg free T leave v).mp h)
  exact ⟨regular_quotient G T reg invol leave no_internal,
    quotient_codegree_two G T free invol leave no_internal⟩

end W68DefectOneOrbit
