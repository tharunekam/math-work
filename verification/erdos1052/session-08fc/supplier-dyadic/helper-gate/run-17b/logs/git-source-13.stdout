import lemmas.DyadicRankF2f3.ForestRanks

/-!
# Subtree cancellation inside an actual forest suffix

The subtree, reachability and Euler comparison are the unchanged constructions
of sess-20261211-2242-f2f3, built on the original ordinary supplier forest.
This module supplies W154's ancestor-first tail comparison for the integer
mass telescope. It does not replace the forest or assume the tail inequality.

Formalization: sess-20261211-2258-08fc.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupplierDyadic08fc

open Erdos1052.SplitForestDyadic

/-- Cancellation and positivity bound an actual subtree's root by its binary
power. No global Euler cap is needed for this non-strict bound. -/
theorem subtree_vertex_le_power {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := DyadicRankF2f3.subtree F nd decreases v hv
    v ≤ 2 ^ (T.vertices.map b).sum := by
  let T := DyadicRankF2f3.subtree F nd decreases v hv
  change v ≤ 2 ^ (T.vertices.map b).sum
  have positive : 0 < T.vertices.prod :=
    List.prod_pos_iff_forall_pos_nat.mpr T.positive
  apply Nat.le_of_mul_le_mul_right (c := T.vertices.prod) _ positive
  calc
    v * T.vertices.prod ≤ v * eulerNum T.vertices :=
      Nat.mul_le_mul_left v (eulerLower T.vertices)
    _ = 2 ^ (T.vertices.map b).sum * T.vertices.prod :=
      DyadicRankF2f3.subtree_cancellation F nd decreases v hv

/-- In an ordering whose earlier vertices are strictly larger than the current
root, the complete descendant subtree lies in that root and its suffix. Its
exact cancellation identity therefore supplies the local tail bound. -/
theorem subtree_suffix_power_bound {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) (pre tail : List Nat)
    (arrange : F.vertices.Perm (pre ++ v :: tail))
    (earlier : ∀ p ∈ pre, v < p) :
    let T := DyadicRankF2f3.subtree F nd decreases v hv
    2 ^ (T.vertices.map b).sum * tail.prod ≤ (v + 1) * eulerNum tail := by
  classical
  let T := DyadicRankF2f3.subtree F nd decreases v hv
  let K := (T.vertices.map b).sum
  let mark := fun p => decide (Reached F.vertices [v] F.children p)
  let selected := tail.filter mark
  change 2 ^ K * tail.prod ≤ (v + 1) * eulerNum tail
  have before : pre.filter mark = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp kept
    have reach : Reached F.vertices [v] F.children p := by
      simpa only [mark, decide_eq_true_eq] using kept
    have below := DyadicRankF2f3.reached_le F decreases reach
    have above := earlier p hp
    omega
  have root : mark v = true := by
    simp only [mark, decide_eq_true_eq]
    exact Reached.root (List.mem_singleton_self v)
  have permutation : T.vertices.Perm (v :: selected) := by
    change (F.vertices.filter mark).Perm (v :: tail.filter mark)
    have filtered := List.Perm.filter mark arrange
    simpa only [List.filter_append, before, List.filter_cons_of_pos root,
      List.nil_append] using filtered
  have product : T.vertices.prod = v * selected.prod := by
    simpa only [List.prod_cons] using permutation.prod_nat
  have numerator : eulerNum T.vertices = (v + 1) * eulerNum selected := by
    simpa only [eulerNum, List.map_cons, List.prod_cons, Nat.succ_eq_add_one] using
      (List.Perm.map Nat.succ permutation).prod_nat
  have cancellation : v * eulerNum T.vertices = 2 ^ K * T.vertices.prod :=
    DyadicRankF2f3.subtree_cancellation F nd decreases v hv
  rw [numerator, product] at cancellation
  have reduced : (v + 1) * eulerNum selected = 2 ^ K * selected.prod := by
    apply Nat.eq_of_mul_eq_mul_left (F.positive v hv)
    calc
      v * ((v + 1) * eulerNum selected) = 2 ^ K * (v * selected.prod) := cancellation
      _ = v * (2 ^ K * selected.prod) := by ac_rfl
  have positive : 0 < selected.prod := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro p hp
    exact T.positive p (permutation.mem_iff.mpr (List.mem_cons_of_mem v hp))
  have ratio : eulerNum selected * tail.prod ≤ eulerNum tail * selected.prod :=
    DyadicRankF2f3.filter_euler_ratio tail mark
  apply Nat.le_of_mul_le_mul_right (c := selected.prod) _ positive
  calc
    (2 ^ K * tail.prod) * selected.prod = (2 ^ K * selected.prod) * tail.prod := by ac_rfl
    _ = ((v + 1) * eulerNum selected) * tail.prod := by rw [reduced]
    _ = (v + 1) * (eulerNum selected * tail.prod) := by ac_rfl
    _ ≤ (v + 1) * (eulerNum tail * selected.prod) := Nat.mul_le_mul_left (v + 1) ratio
    _ = ((v + 1) * eulerNum tail) * selected.prod := by ac_rfl

end SupplierDyadic08fc
