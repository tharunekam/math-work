import lemmas.DyadicRankF2f3.Subtree
import lemmas.DyadicRankF2f3.ForestRanks

noncomputable section

/- Exact bridge types against the original OrdinaryForest and Reached.
   Original dependencies are separately source-pinned and kernel-replayed. -/
open Erdos1052.SplitForestDyadic
open DyadicRankF2f3
open scoped Classical

section SubtreeTypes
variable {b s : Nat → Nat}
example (F : OrdinaryForest b s) {p q : Nat}
    (hp : p ∈ F.vertices) (hq : q ∈ F.children p) : q ∈ F.vertices :=
  forest_child_mem F hp hq
example (F : OrdinaryForest b s) {v q : Nat}
    (hv : v ∈ F.vertices) (reach : Reached F.vertices [v] F.children q) :
    q ∈ F.vertices := reached_mem F hv reach
example (F : OrdinaryForest b s)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    {v q : Nat} (reach : Reached F.vertices [v] F.children q) : q ≤ v :=
  reached_le F decreases reach
example (F : OrdinaryForest b s) (large : ∀ p ∈ F.vertices, 1 < p) :
    ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p := forest_children_lt F large

variable (F : OrdinaryForest b s) (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices)
example : OrdinaryForest b s := subtree F nd decreases v hv
example : (subtree F nd decreases v hv).vertices =
    F.vertices.filter (fun q => decide (Reached F.vertices [v] F.children q)) :=
  subtree_vertices F nd decreases v hv
example : (subtree F nd decreases v hv).roots = [v] := subtree_roots F nd decreases v hv
example : (subtree F nd decreases v hv).children = F.children := subtree_children F nd decreases v hv
example : (subtree F nd decreases v hv).vertices ⊆ F.vertices := subtree_subset F nd decreases v hv
example : (subtree F nd decreases v hv).vertices.Nodup := subtree_nodup F nd decreases v hv
example {q : Nat} : q ∈ (subtree F nd decreases v hv).vertices ↔
    Reached F.vertices [v] F.children q := subtree_mem_iff F nd decreases v hv
example : v ∈ (subtree F nd decreases v hv).vertices := subtree_root_mem F nd decreases v hv
example {q : Nat} (hq : q ∈ (subtree F nd decreases v hv).vertices) : q ≤ v :=
  subtree_vertex_le F nd decreases v hv hq
end SubtreeTypes

/- Generic Euler comparisons, with their exact positivity premises. -/
example (xs : List Nat) (pick : Nat → Bool) :
    eulerNum (xs.filter pick) * xs.prod ≤ eulerNum xs * (xs.filter pick).prod :=
  filter_euler_ratio xs pick
example (xs : List Nat) (pick : Nat → Bool) (X : Nat)
    (positive : ∀ p ∈ xs, 0 < p)
    (cap : X * eulerNum xs < (X + 1) * xs.prod) :
    X * eulerNum (xs.filter pick) < (X + 1) * (xs.filter pick).prod :=
  filter_euler_cap xs pick X positive cap
example (xs : List Nat) (nonempty : xs ≠ []) (positive : ∀ p ∈ xs, 0 < p) :
    xs.prod < eulerNum xs := strict_euler_lower xs nonempty positive
example {b s : Nat → Nat} (F : OrdinaryForest b s) (X : Nat)
    (cap : X * eulerNum F.vertices < (X + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) : X < v := forest_vertex_gt_scale F X cap v hv

/- Public dependency results plus the existing noncomputable selection. -/
#print axioms Erdos1052.SplitForestDyadic.deficit
#print axioms Erdos1052.SplitForestDyadic.exponents
#print axioms Erdos1052.SplitForestDyadic.leastPrimeFactorBound
#print axioms Erdos1052.SplitForestDyadic.normalizedBounds
#print axioms Erdos1052.SplitForestDyadic.splitValuations
#print axioms Erdos1052.SplitForestDyadic.forestCancellation
#print axioms Erdos1052.SplitForestDyadic.eulerLower
#print axioms Erdos1052.SplitForestDyadic.eulerUpper
#print axioms Erdos1052.SplitForestDyadic.memberEuler
#print axioms Erdos1052.SplitForestDyadic.anchorEuler
#print axioms Erdos1052.SplitForestDyadic.anchorBinary
#print axioms Erdos1052.SplitForestDyadic.fullForestBound
#print axioms Erdos1052.SplitForestDyadic.OrdinaryForest.select
#print axioms Erdos1052.SplitForestDyadic.OrdinaryForest.selectSubset
#print axioms Erdos1052.SplitForestDyadic.OrdinaryForest.selectNodup
#print axioms Erdos1052.SplitForestDyadic.OrdinaryForest.selectRoot
#print axioms Erdos1052.SplitForestDyadic.OrdinaryForest.selectChild
#print axioms Erdos1052.SplitForestDyadic.OrdinaryForest.disjointSelections
#print axioms DyadicRankF2f3.forest_child_mem
#print axioms DyadicRankF2f3.reached_mem
#print axioms DyadicRankF2f3.reached_le
#print axioms DyadicRankF2f3.forest_children_lt
#print axioms DyadicRankF2f3.subtree
#print axioms DyadicRankF2f3.subtree_vertices
#print axioms DyadicRankF2f3.subtree_roots
#print axioms DyadicRankF2f3.subtree_children
#print axioms DyadicRankF2f3.subtree_subset
#print axioms DyadicRankF2f3.subtree_nodup
#print axioms DyadicRankF2f3.subtree_mem_iff
#print axioms DyadicRankF2f3.subtree_root_mem
#print axioms DyadicRankF2f3.subtree_vertex_le
#print axioms DyadicRankF2f3.filter_euler_ratio
#print axioms DyadicRankF2f3.filter_euler_cap
#print axioms DyadicRankF2f3.strict_euler_lower
#print axioms DyadicRankF2f3.forest_vertex_gt_scale

/- Actual cancellation and the final cap-derived rank interface. -/
example {b s : Nat → Nat} (F : OrdinaryForest b s) (L : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod) :
    ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p := forest_descends_of_cap F L cap
example {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := subtree F nd decreases v hv
    v * eulerNum T.vertices = 2 ^ (T.vertices.map b).sum * T.vertices.prod :=
  subtree_cancellation F nd decreases v hv
example {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (L : Nat) (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := subtree F nd decreases v hv
    let K := (T.vertices.map b).sum
    L < K ∧ 2 ^ (2 * L + (K - L)) < v * (2 ^ L + 1) :=
  free_subtree_rank F nd decreases L cap v hv
example {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := subtree F nd (forest_descends_of_cap F L cap) v hv
    let K := (T.vertices.map b).sum
    L < K ∧ 2 ^ (2 * L + (K - L)) < v * (2 ^ L + 1) :=
  capped_forest_rank F nd L cap v hv

#print axioms DyadicRankF2f3.forest_descends_of_cap
#print axioms DyadicRankF2f3.subtree_cancellation
#print axioms DyadicRankF2f3.free_subtree_rank
#print axioms DyadicRankF2f3.capped_forest_rank
