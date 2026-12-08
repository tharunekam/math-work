import SplitForestManySelections

namespace Erdos1052.SplitForestDyadic

/-- The selector of the ordinary root primes belonging to one factor. -/
def groupSelector (group : List Nat) (p : Nat) : Bool := decide (p ∈ group)

namespace OrdinaryForest

variable {bin val : Nat → Nat} (F : OrdinaryForest bin val)

/-- Multiplicity in the supplied list proves that root groups are disjoint.
Filtering the original roots recovers each group's exact multiset, and the
separate binary root list cannot contribute to any group. -/
theorem groupRootData (nd : F.vertices.Nodup) {binary rest : List Nat} {groups : List (List Nat)}
    (partition : F.roots.Perm (binary ++ (groups.flatten ++ rest))) :
    (groups.map groupSelector).Pairwise
        (fun l r => ∀ q ∈ F.roots, l q = true → r q = true → False) ∧
      (∀ g ∈ groups, (F.roots.filter (groupSelector g)).Perm g) ∧
      (∀ g ∈ groups, ∀ p ∈ binary, groupSelector g p = false) := by
  have rootsNd := (List.pairwise_append.mp (F.supplied.nodup nd)).1
  have top := List.pairwise_append.mp (partition.nodup rootsNd)
  have flat := (List.pairwise_append.mp top.2.1).1
  have split := List.pairwise_flatten.mp flat
  refine ⟨List.pairwise_map.mpr (split.2.imp ?_), ?_, ?_⟩
  · intro l r noCommon q _ left right
    exact noCommon q (of_decide_eq_true left) q (of_decide_eq_true right) rfl
  · intro g member
    apply (List.perm_ext_iff_of_nodup (rootsNd.filter _) (split.1 g member)).mpr
    intro q
    simp only [List.mem_filter, groupSelector, decide_eq_true_eq]
    refine ⟨And.right, fun hq => ⟨?_, hq⟩⟩
    exact partition.mem_iff.mpr (List.mem_append_right _
      (List.mem_append_left _ (List.mem_flatten.mpr ⟨g, member, hq⟩)))
  · intro g member p old
    apply decide_eq_false
    intro h
    exact top.2.2 p old p (List.mem_append_left _ (List.mem_flatten.mpr ⟨g, member, h⟩)) rfl

/-- Concrete groups of supplied roots give their exact root products and the
aggregate Euler and binary bounds. No pairwise-coprimality premise is needed. -/
theorem groupAnchorBounds (nd : F.vertices.Nodup) {binary rest : List Nat} {groups : List (List Nat)}
    (partition : F.roots.Perm (binary ++ (groups.flatten ++ rest)))
    (five : 5 ∈ binary) (thirteen : 13 ∈ binary)
    (three : 3 ∈ F.children 5) (seven : 7 ∈ F.children 13)
    {a e : Nat} (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum F.vertices =
      2 * 2 ^ a * 53 ^ e * F.vertices.prod) (odd : F.vertices.prod % 2 = 1) :
    let U := F.sectorVertices nd (groups.map groupSelector)
    (∀ g ∈ groups, (F.select nd (groupSelector g)).roots.prod = g.prod) ∧
      64 * eulerNum U < 65 * U.prod ∧ (U.map bin).sum + 7 ≤ a := by
  obtain ⟨separate, capture, exclude⟩ := F.groupRootData nd partition
  refine ⟨fun g mem => (capture g mem).prod_nat, ?_⟩
  apply F.sectorAnchorBounds nd separate
    (partition.mem_iff.mpr (List.mem_append_left _ five))
    (partition.mem_iff.mpr (List.mem_append_left _ thirteen)) three seven _ unitary odd
  intro pick member
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
  exact ⟨exclude g hg 5 five, exclude g hg 13 thirteen⟩

end OrdinaryForest
end Erdos1052.SplitForestDyadic
