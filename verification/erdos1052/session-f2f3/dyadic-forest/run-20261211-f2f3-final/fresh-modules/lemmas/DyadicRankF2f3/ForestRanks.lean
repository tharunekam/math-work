import lemmas.DyadicRankF2f3.Subtree

/-!
# Euler comparisons and ranks for actual ordinary subtrees

The OrdinaryForest type, Euler numerator and original cancellation theorem are
unchanged 788f sources. These new comparisons supply W154's per-vertex rank
premises without assuming the desired subtree identity.

Formalization: sess-20261211-2242-f2f3.
-/

namespace DyadicRankF2f3

open Erdos1052.SplitForestDyadic

/-- Removing factors from an Euler product can only decrease its ratio. -/
theorem filter_euler_ratio (xs : List Nat) (pick : Nat → Bool) :
    eulerNum (xs.filter pick) * xs.prod ≤
      eulerNum xs * (xs.filter pick).prod := by
  induction xs with
  | nil => simp [eulerNum]
  | cons p xs ih =>
    by_cases hp : pick p = true
    · rw [List.filter_cons_of_pos hp]
      change ((p + 1) * eulerNum (xs.filter pick)) * (p * xs.prod) ≤
        ((p + 1) * eulerNum xs) * (p * (xs.filter pick).prod)
      calc
        _ = (p * (p + 1)) * (eulerNum (xs.filter pick) * xs.prod) := by ac_rfl
        _ ≤ (p * (p + 1)) * (eulerNum xs * (xs.filter pick).prod) :=
          Nat.mul_le_mul_left _ ih
        _ = _ := by ac_rfl
    · rw [List.filter_cons_of_neg hp]
      change eulerNum (xs.filter pick) * (p * xs.prod) ≤
        ((p + 1) * eulerNum xs) * (xs.filter pick).prod
      calc
        _ = p * (eulerNum (xs.filter pick) * xs.prod) := by ac_rfl
        _ ≤ p * (eulerNum xs * (xs.filter pick).prod) := Nat.mul_le_mul_left _ ih
        _ ≤ (p + 1) * (eulerNum xs * (xs.filter pick).prod) :=
          Nat.mul_le_mul_right _ (Nat.le_succ p)
        _ = _ := by ac_rfl

/-- A strict global Euler cap passes to every filtered sublist. -/
theorem filter_euler_cap (xs : List Nat) (pick : Nat → Bool) (X : Nat)
    (positive : ∀ p ∈ xs, 0 < p)
    (cap : X * eulerNum xs < (X + 1) * xs.prod) :
    X * eulerNum (xs.filter pick) < (X + 1) * (xs.filter pick).prod := by
  have ratio := filter_euler_ratio xs pick
  have hp : 0 < (xs.filter pick).prod :=
    List.prod_pos_iff_forall_pos_nat.mpr (fun p h => positive p (List.mem_filter.mp h).1)
  have bound : (X * eulerNum (xs.filter pick)) * xs.prod <
      ((X + 1) * (xs.filter pick).prod) * xs.prod := by
    calc
      _ = X * (eulerNum (xs.filter pick) * xs.prod) := by ac_rfl
      _ ≤ X * (eulerNum xs * (xs.filter pick).prod) := Nat.mul_le_mul_left X ratio
      _ = (X * eulerNum xs) * (xs.filter pick).prod := by ac_rfl
      _ < ((X + 1) * xs.prod) * (xs.filter pick).prod :=
        Nat.mul_lt_mul_of_pos_right cap hp
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right bound

/-- A nonempty positive list has a strictly larger Euler numerator. -/
theorem strict_euler_lower (xs : List Nat) (nonempty : xs ≠ [])
    (positive : ∀ p ∈ xs, 0 < p) : xs.prod < eulerNum xs := by
  cases xs with
  | nil => exact False.elim (nonempty rfl)
  | cons p xs =>
    have ht : 0 < xs.prod := List.prod_pos_iff_forall_pos_nat.mpr
      (fun q h => positive q (List.mem_cons_of_mem p h))
    change p * xs.prod < (p + 1) * eulerNum xs
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) ht)
      (Nat.mul_le_mul_left (p + 1) (eulerLower xs))

/-- The global Euler cap itself forces every forest vertex above the scale. -/
theorem forest_vertex_gt_scale {b s : Nat → Nat} (F : OrdinaryForest b s)
    (X : Nat) (cap : X * eulerNum F.vertices < (X + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) : X < v := by
  have member := memberEuler hv
  have bound : (X * (v + 1)) * F.vertices.prod <
      (v * (X + 1)) * F.vertices.prod := by
    calc
      _ = X * ((v + 1) * F.vertices.prod) := by ac_rfl
      _ ≤ X * (v * eulerNum F.vertices) := Nat.mul_le_mul_left X member
      _ = v * (X * eulerNum F.vertices) := by ac_rfl
      _ < v * ((X + 1) * F.vertices.prod) :=
        Nat.mul_lt_mul_of_pos_left cap (F.positive v hv)
      _ = _ := by ac_rfl
  have reduced := Nat.lt_of_mul_lt_mul_right bound
  simp only [Nat.mul_add, Nat.mul_one] at reduced
  rw [Nat.mul_comm v X] at reduced
  omega

/-- The strict dyadic Euler cap rules out vertex 1, so the actual local
factorizations make all child edges decrease. -/
theorem forest_descends_of_cap {b s : Nat → Nat} (F : OrdinaryForest b s)
    (L : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod) :
    ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p := by
  apply forest_children_lt F
  intro p hp
  have h := forest_vertex_gt_scale F (2 ^ L) cap p hp
  have positive : 0 < 2 ^ L := Nat.pow_pos (by decide)
  omega

/-- The original cancellation theorem applies to the constructed internal
subtree, with zero repeated-prime valuation throughout a free forest. -/
theorem subtree_cancellation {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := subtree F nd decreases v hv
    v * eulerNum T.vertices = 2 ^ (T.vertices.map b).sum * T.vertices.prod := by
  let T := subtree F nd decreases v hv
  change v * eulerNum T.vertices = 2 ^ (T.vertices.map b).sum * T.vertices.prod
  have cancellation := forestCancellation T.supplied T.factor
  have zeros : (T.vertices.map (fun _ : Nat => 0)).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  have roots : T.roots = [v] := rfl
  simpa only [zeros, Nat.pow_zero, Nat.mul_one, roots, List.prod_cons,
    List.prod_nil] using cancellation.symm

/-- The constructed subtree yields both the positive rank and the exact
vertex inequality used in the quadratic product theorem. -/
theorem free_subtree_rank {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (L : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := subtree F nd decreases v hv
    let K := (T.vertices.map b).sum
    L < K ∧ 2 ^ (2 * L + (K - L)) < v * (2 ^ L + 1) := by
  classical
  let T := subtree F nd decreases v hv
  let K := (T.vertices.map b).sum
  change L < K ∧ 2 ^ (2 * L + (K - L)) < v * (2 ^ L + 1)
  have root : v ∈ T.vertices := subtree_root_mem F nd decreases v hv
  have nonempty : T.vertices ≠ [] := by intro empty; simp only [empty, List.not_mem_nil] at root
  have numerator := strict_euler_lower T.vertices nonempty T.positive
  have cancellation : v * eulerNum T.vertices = 2 ^ K * T.vertices.prod :=
    subtree_cancellation F nd decreases v hv
  have vertex_below : v < 2 ^ K := by
    have h := Nat.mul_lt_mul_of_pos_left numerator (F.positive v hv)
    rw [cancellation] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have vertex_above := forest_vertex_gt_scale F (2 ^ L) cap v hv
  have power_lt : 2 ^ L < 2 ^ K := Nat.lt_trans vertex_above vertex_below
  have rank_positive : L < K :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp power_lt
  have cap_subtree : 2 ^ L * eulerNum T.vertices <
      (2 ^ L + 1) * T.vertices.prod := by
    change 2 ^ L * eulerNum ((subtree F nd decreases v hv).vertices) <
      (2 ^ L + 1) * ((subtree F nd decreases v hv).vertices).prod
    rw [subtree_vertices]
    exact filter_euler_cap F.vertices _ (2 ^ L) F.positive cap
  have scaled : (2 ^ L * 2 ^ K) * T.vertices.prod <
      (v * (2 ^ L + 1)) * T.vertices.prod := by
    calc
      _ = 2 ^ L * (v * eulerNum T.vertices) := by rw [cancellation]; ac_rfl
      _ = v * (2 ^ L * eulerNum T.vertices) := by ac_rfl
      _ < v * ((2 ^ L + 1) * T.vertices.prod) :=
        Nat.mul_lt_mul_of_pos_left cap_subtree (F.positive v hv)
      _ = _ := by ac_rfl
  have reduced := Nat.lt_of_mul_lt_mul_right scaled
  refine ⟨rank_positive, ?_⟩
  have exponent : 2 * L + (K - L) = L + K := by omega
  rw [exponent, Nat.pow_add]
  exact reduced

/-- The cap supplies the edge hypothesis internally: the final forest rank
statement requires no separate acyclicity premise. -/
theorem capped_forest_rank {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := subtree F nd (forest_descends_of_cap F L cap) v hv
    let K := (T.vertices.map b).sum
    L < K ∧ 2 ^ (2 * L + (K - L)) < v * (2 ^ L + 1) :=
  free_subtree_rank F nd (forest_descends_of_cap F L cap) L cap v hv

end DyadicRankF2f3
