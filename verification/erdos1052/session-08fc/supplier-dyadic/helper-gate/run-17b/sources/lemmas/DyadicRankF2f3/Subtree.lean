import SplitForestReachability

/- Internal-root subtrees of the existing ordinary supplier forest.
   Reuses the original 788f OrdinaryForest and Reached definitions unchanged.
   Formal adaptation: sess-20261211-2242-f2f3. -/

namespace DyadicRankF2f3

open Erdos1052.SplitForestDyadic
open scoped Classical

variable {b s : Nat → Nat}

/-- A child recorded by the supplier permutation is an existing vertex. -/
theorem forest_child_mem (F : OrdinaryForest b s) {p q : Nat}
    (hp : p ∈ F.vertices) (hq : q ∈ F.children p) : q ∈ F.vertices :=
  F.supplied.mem_iff.mpr
    (List.mem_append_right _ (List.mem_flatMap_of_mem hp hq))

/-- Reachability from an existing vertex never leaves the original forest. -/
theorem reached_mem (F : OrdinaryForest b s) {v q : Nat}
    (hv : v ∈ F.vertices) (reach : Reached F.vertices [v] F.children q) :
    q ∈ F.vertices := by
  induction reach with
  | root member =>
    have eq := List.mem_singleton.mp member
    simpa only [eq] using hv
  | next hp _ edge _ => exact forest_child_mem F hp edge

/-- Every vertex below a root is at most that root when all edges decrease. -/
theorem reached_le (F : OrdinaryForest b s)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    {v q : Nat} (reach : Reached F.vertices [v] F.children q) : q ≤ v := by
  induction reach with
  | root member => have eq := List.mem_singleton.mp member; omega
  | next hp _ edge ih => have step := decreases _ hp _ edge; omega

private theorem member_le_product (xs : List Nat) (positive : ∀ p ∈ xs, 0 < p)
    {q : Nat} (member : q ∈ xs) : q ≤ xs.prod := by
  induction xs with
  | nil => simp at member
  | cons p xs ih =>
    have pp : 1 ≤ p := positive p (List.mem_cons_self ..)
    have rest : ∀ r ∈ xs, 0 < r :=
      fun r hr => positive r (List.mem_cons_of_mem p hr)
    have prodPos : 1 ≤ xs.prod := List.prod_pos_iff_forall_pos_nat.mpr rest
    rcases List.mem_cons.mp member with eq | mem
    · subst q
      change p ≤ p * xs.prod
      calc
        p = p * 1 := by simp
        _ ≤ p * xs.prod := Nat.mul_le_mul_left p prodPos
    · change q ≤ p * xs.prod
      calc
        q ≤ xs.prod := ih rest mem
        _ = 1 * xs.prod := by simp
        _ ≤ p * xs.prod := Nat.mul_le_mul_right xs.prod pp

/-- Vertices larger than one and positive binary factors force every child
to be smaller than its parent. The extra size premise excludes the self-cycle at 1. -/
theorem forest_children_lt (F : OrdinaryForest b s)
    (large : ∀ p ∈ F.vertices, 1 < p) :
    ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p := by
  intro p hp q hq
  have positive : ∀ r ∈ F.children p, 0 < r :=
    fun r hr => F.positive r (forest_child_mem F hp hr)
  have childBound := member_le_product (F.children p) positive hq
  have binary : 2 ≤ 2 ^ b p := by
    have growth := Nat.pow_le_pow_right (by decide : 0 < 2) (F.evenFactor p hp)
    simpa only [Nat.pow_one] using growth
  have repeated : 1 ≤ 53 ^ s p := Nat.pow_pos (by decide)
  have scale : 2 ≤ 2 ^ b p * 53 ^ s p := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul binary repeated
  have combined := Nat.mul_le_mul scale childBound
  rw [← F.factor p hp] at combined
  have parentLarge := large p hp
  omega

private theorem filtered_children_sublist (vertices : List Nat)
    (children : Nat → List Nat) (keep : Nat → Bool) :
    ((vertices.filter keep).flatMap children).Sublist (vertices.flatMap children) := by
  induction vertices with
  | nil => exact List.Sublist.refl _
  | cons p vertices ih =>
    by_cases hp : keep p = true
    · simpa only [List.filter_cons_of_pos hp, List.flatMap_cons] using
        ih.append_left (children p)
    · simpa only [List.filter_cons_of_neg hp, List.flatMap_cons] using
        (List.sublist_append_of_sublist_right (l₁ := children p) ih)

/-- Cut the full descendant tree at any internal vertex. The root and every
child retain their original successor factorization. -/
noncomputable def subtree (F : OrdinaryForest b s) (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) : OrdinaryForest b s := by
  classical
  let keep := fun q => decide (Reached F.vertices [v] F.children q)
  let vertices := F.vertices.filter keep
  have member (q : Nat) : q ∈ vertices ↔ Reached F.vertices [v] F.children q := by
    change q ∈ F.vertices.filter keep ↔ _
    simp only [List.mem_filter, keep, decide_eq_true_eq]
    exact ⟨And.right, fun reach => ⟨reached_mem F hv reach, reach⟩⟩
  have verticesNd : vertices.Nodup := nd.filter keep
  have allChildrenNd : (F.vertices.flatMap F.children).Nodup :=
    (List.pairwise_append.mp (F.supplied.nodup nd)).2.1
  have childrenNd : (vertices.flatMap F.children).Nodup :=
    (filtered_children_sublist F.vertices F.children keep).nodup allChildrenNd
  have rootNotChild : v ∉ vertices.flatMap F.children := by
    intro edge
    obtain ⟨p, hp, vp⟩ := List.mem_flatMap.mp edge
    have pv := reached_le F decreases ((member p).mp hp)
    have pm : p ∈ F.vertices := (List.mem_filter.mp hp).1
    have vp' := decreases p pm v vp
    omega
  have cover : vertices.Perm ([v] ++ vertices.flatMap F.children) := by
    apply (List.perm_ext_iff_of_nodup verticesNd
      (List.nodup_cons.mpr ⟨rootNotChild, childrenNd⟩)).mpr
    intro q
    constructor
    · intro hq
      have reach := (member q).mp hq
      cases reach with
      | root root => exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp root))
      | next hp parent edge =>
        exact List.mem_cons_of_mem v
          (List.mem_flatMap_of_mem ((member _).mpr parent) edge)
    · intro hq
      rcases List.mem_cons.mp hq with root | child
      · exact (member q).mpr (.root (List.mem_singleton.mpr root))
      · obtain ⟨p, hp, edge⟩ := List.mem_flatMap.mp child
        have pm : p ∈ F.vertices := (List.mem_filter.mp hp).1
        exact (member q).mpr (.next pm ((member p).mp hp) edge)
  exact {
    vertices := vertices
    roots := [v]
    children := F.children
    supplied := cover
    factor := fun p hp => F.factor p (List.mem_filter.mp hp).1
    positive := fun p hp => F.positive p (List.mem_filter.mp hp).1
    evenFactor := fun p hp => F.evenFactor p (List.mem_filter.mp hp).1 }

variable (F : OrdinaryForest b s) (nd : F.vertices.Nodup)
  (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
  (v : Nat) (hv : v ∈ F.vertices)

theorem subtree_vertices : (subtree F nd decreases v hv).vertices =
    F.vertices.filter (fun q => decide (Reached F.vertices [v] F.children q)) := rfl

theorem subtree_roots : (subtree F nd decreases v hv).roots = [v] := rfl

theorem subtree_children : (subtree F nd decreases v hv).children = F.children := rfl

theorem subtree_subset : (subtree F nd decreases v hv).vertices ⊆ F.vertices :=
  fun _ h => (List.mem_filter.mp h).1

theorem subtree_nodup : (subtree F nd decreases v hv).vertices.Nodup := nd.filter _

theorem subtree_mem_iff {q : Nat} : q ∈ (subtree F nd decreases v hv).vertices ↔
    Reached F.vertices [v] F.children q := by
  rw [subtree_vertices]
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun reach => ⟨reached_mem F hv reach, reach⟩⟩

theorem subtree_root_mem : v ∈ (subtree F nd decreases v hv).vertices :=
  (subtree_mem_iff F nd decreases v hv).mpr (.root (List.mem_singleton_self v))

theorem subtree_vertex_le {q : Nat} (hq : q ∈ (subtree F nd decreases v hv).vertices) :
    q ≤ v := reached_le F decreases ((subtree_mem_iff F nd decreases v hv).mp hq)

end DyadicRankF2f3
