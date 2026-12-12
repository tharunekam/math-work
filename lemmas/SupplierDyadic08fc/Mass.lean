import SupplierDyadic08fc.Normalization
import SupplierDyadic08fc.EulerProducts
import SupplierDyadic08fc.Scale
import SupplierDyadic08fc.TailSuffix
import lemmas.DyadicRankF2f3.Count

/-!
# Dyadic mass from the actual free supplier forest

The vertices, complete descendant subtrees and their exact binary exponents
come from the unchanged ordinary forest and f2f3 subtree constructions. Sorting
the actual vertices supplies the ancestor-first suffix inequalities; neither
those inequalities nor the desired mass bounds are assumptions.

Original mathematical argument: W154, DYADIC-SUBTREE-TAIL.md.
Subtree construction/rank interfaces: sess-20261211-2242-f2f3 and inherited
ordinary forest contributors. Formalization: sess-20261211-2258-08fc.
-/

namespace SupplierDyadic08fc

open Erdos1052.SplitForestDyadic

/-- The actual full descendant subtree's binary exponent, defined independently
of any proof that the root belongs to the forest. -/
noncomputable def subtreeLevel {b s : Nat → Nat} (F : OrdinaryForest b s)
    (v : Nat) : Nat := by
  classical
  exact ((F.vertices.filter (fun p => decide (Reached F.vertices [v] F.children p))).map b).sum

private theorem actual_rank {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    L < subtreeLevel F v ∧
      2 ^ (2 * L + (subtreeLevel F v - L)) < v * (2 ^ L + 1) := by
  classical
  simpa only [DyadicRankF2f3.subtree_vertices, subtreeLevel] using
    DyadicRankF2f3.capped_forest_rank F nd L cap v hv

/-- The actual vertex and subtree rank obey the numerical product interface. -/
theorem free_component_rank {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    L < subtreeLevel F v ∧
      2 ^ (2 * L + (subtreeLevel F v - L)) < v * (2 ^ L + 1) :=
  actual_rank F nd L (strict_euler_cap F L q hL hq root_identity euler_cap) v hv

private theorem common_power (H L K : Nat) (low : L ≤ K) (high : K - L ≤ H) :
    2 ^ (H - (K - L)) * 2 ^ K = 2 ^ (H + L) := by
  rw [← Nat.pow_add]
  congr 1
  omega

private theorem descending_perm (xs : List Nat) (nd : xs.Nodup) :
    ∃ ordered : List Nat, ordered.Perm xs ∧ ordered.Pairwise (fun a b => b < a) := by
  let compare := fun a b : Nat => decide (b ≤ a)
  let ordered := xs.mergeSort compare
  have permutation : ordered.Perm xs := List.mergeSort_perm xs compare
  have trans : ∀ a b c : Nat, compare a b = true → compare b c = true → compare a c = true := by
    intro a b c hab hbc
    simp only [compare, decide_eq_true_eq] at *
    omega
  have total : ∀ a b : Nat, (compare a b || compare b a) = true := by
    intro a b
    simp only [compare, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have weak : ordered.Pairwise (fun a b => b ≤ a) := by
    simpa only [ordered, compare, decide_eq_true_eq] using List.pairwise_mergeSort trans total xs
  have distinct : ordered.Nodup := permutation.symm.nodup nd
  have strict : ordered.Pairwise (fun a b => b < a) :=
    List.Pairwise.imp (fun {a b} h => by omega) (weak.and distinct)
  exact ⟨ordered, permutation, strict⟩

private theorem actual_tail_bound {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (L H : Nat)
    (rank_low : ∀ v ∈ F.vertices, L ≤ subtreeLevel F v)
    (rank_high : ∀ v ∈ F.vertices, subtreeLevel F v - L ≤ H)
    (rest pre : List Nat)
    (arrange : F.vertices.Perm (pre ++ rest))
    (earlier : ∀ p ∈ pre, ∀ v ∈ rest, v < p)
    (ordered : rest.Pairwise (fun a b => b < a)) :
    TailBound (2 ^ (H + L)) (fun v => 2 ^ (H - (subtreeLevel F v - L))) rest := by
  classical
  let w := fun v => 2 ^ (H - (subtreeLevel F v - L))
  change TailBound (2 ^ (H + L)) w rest
  induction rest generalizing pre with
  | nil => trivial
  | cons v tail ih =>
    have hv : v ∈ F.vertices := arrange.mem_iff.mpr
      (List.mem_append_right pre List.mem_cons_self)
    have suffix : 2 ^ subtreeLevel F v * tail.prod ≤ (v + 1) * eulerNum tail := by
      simpa only [DyadicRankF2f3.subtree_vertices, subtreeLevel] using
        subtree_suffix_power_bound F nd decreases v hv pre tail arrange
          (fun p hp => earlier p hp v List.mem_cons_self)
    have power : w v * 2 ^ subtreeLevel F v = 2 ^ (H + L) :=
      common_power H L (subtreeLevel F v) (rank_low v hv) (rank_high v hv)
    have head : 2 ^ (H + L) * tail.prod ≤ w v * (v + 1) * eulerNum tail := calc
      _ = (w v * 2 ^ subtreeLevel F v) * tail.prod := by rw [power]
      _ = w v * (2 ^ subtreeLevel F v * tail.prod) := by ac_rfl
      _ ≤ w v * ((v + 1) * eulerNum tail) := Nat.mul_le_mul_left (w v) suffix
      _ = _ := by ac_rfl
    have order_parts := List.pairwise_cons.mp ordered
    have next_arrange : F.vertices.Perm ((pre ++ [v]) ++ tail) := by
      simpa only [List.append_assoc, List.singleton_append] using arrange
    have next_earlier : ∀ p ∈ pre ++ [v], ∀ u ∈ tail, u < p := by
      intro p hp u hu
      rcases List.mem_append.mp hp with old | newest
      · exact earlier p old u (List.mem_cons_of_mem v hu)
      · have eq : p = v := List.mem_singleton.mp newest
        subst p
        exact order_parts.1 u hu
    exact ⟨head, ih (pre ++ [v]) next_arrange next_earlier order_parts.2⟩

private theorem actual_gap_bounds {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L H : Nat)
    (cap : 2 ^ L * eulerNum F.vertices < (2 ^ L + 1) * F.vertices.prod)
    (rank_high : ∀ v ∈ F.vertices, subtreeLevel F v - L ≤ H) :
    let M := (F.vertices.map (fun v => 2 ^ (H - (subtreeLevel F v - L)))).sum
    M * F.vertices.prod ≤ 2 ^ (H + L) * (eulerNum F.vertices - F.vertices.prod) ∧
      2 ^ (H + L) * (eulerNum F.vertices - F.vertices.prod) ≤ M * eulerNum F.vertices := by
  classical
  let w := fun v => 2 ^ (H - (subtreeLevel F v - L))
  let decreases := DyadicRankF2f3.forest_descends_of_cap F L cap
  have rank_low : ∀ v ∈ F.vertices, L ≤ subtreeLevel F v :=
    fun v hv => Nat.le_of_lt (actual_rank F nd L cap v hv).1
  have bounded : ∀ v ∈ F.vertices, w v * v ≤ 2 ^ (H + L) := by
    intro v hv
    have vertex : v ≤ 2 ^ subtreeLevel F v := by
      simpa only [DyadicRankF2f3.subtree_vertices, subtreeLevel] using
        subtree_vertex_le_power F nd decreases v hv
    calc
      w v * v ≤ w v * 2 ^ subtreeLevel F v := Nat.mul_le_mul_left (w v) vertex
      _ = 2 ^ (H + L) := common_power H L (subtreeLevel F v) (rank_low v hv) (rank_high v hv)
  have upper := weighted_prod_le_gap F.vertices w (2 ^ (H + L)) bounded
  obtain ⟨ordered, permutation, order⟩ := descending_perm F.vertices nd
  have tail_bound : TailBound (2 ^ (H + L)) w ordered :=
    actual_tail_bound F nd decreases L H rank_low rank_high ordered []
      (by simpa only [List.nil_append] using permutation.symm) (by simp) order
  have telescope := gap_le_weighted_euler ordered w (2 ^ (H + L)) tail_bound
  have product : ordered.prod = F.vertices.prod := permutation.prod_nat
  have numerator : eulerNum ordered = eulerNum F.vertices := by
    simpa only [eulerNum] using (List.Perm.map Nat.succ permutation).prod_nat
  have weight_sum : (ordered.map w).sum = (F.vertices.map w).sum :=
    (List.Perm.map w permutation).sum_nat
  rw [product, numerator, weight_sum] at telescope
  refine ⟨upper, ?_⟩
  calc
    _ ≤ eulerNum F.vertices * (F.vertices.map w).sum := telescope
    _ = (F.vertices.map w).sum * eulerNum F.vertices := Nat.mul_comm _ _

/-- The actual finite free component supplies both exact weak dyadic mass
inputs. The common denominator only bounds the ranks already defined by its
actual descendant subtrees. -/
theorem free_component_mass {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L q H : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (level : L ≤ H)
    (ranks : ∀ v ∈ F.vertices, subtreeLevel F v - L ≤ H) :
    DyadicRankF2f3.mass H (F.vertices.map (fun v => subtreeLevel F v - L)) < 2 ^ H ∧
      2 ^ H - 2 ^ (H - L) ≤
        DyadicRankF2f3.mass H (F.vertices.map (fun v => subtreeLevel F v - L)) := by
  let M := (F.vertices.map (fun v => 2 ^ (H - (subtreeLevel F v - L)))).sum
  have cap := strict_euler_cap F L q hL hq root_identity euler_cap
  have comparisons := actual_gap_bounds F nd L H cap ranks
  have positive : 0 < eulerNum F.vertices :=
    Nat.lt_of_lt_of_le (List.prod_pos_iff_forall_pos_nat.mpr F.positive) (eulerLower _)
  have below : M < 2 ^ H :=
    scaled_mass_lt M _ _ H L (eulerLower _) cap comparisons.1
  have near : 2 ^ H - 2 ^ (H - L) ≤ M :=
    scaled_mass_near M _ _ H L positive (eulerLower _) level
      (threshold_cross F L q hL hq root_identity euler_cap) comparisons.2
  simpa only [DyadicRankF2f3.mass, List.map_map, Function.comp_def, M] using And.intro below near

/-- For indices at least five, the actual forest mass lies strictly above the
weak threshold; no strict telescope hypothesis is introduced. -/
theorem free_component_mass_strict {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L q H : Nat) (hL : 2 ≤ L) (hq : 5 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (level : L ≤ H)
    (ranks : ∀ v ∈ F.vertices, subtreeLevel F v - L ≤ H) :
    DyadicRankF2f3.mass H (F.vertices.map (fun v => subtreeLevel F v - L)) < 2 ^ H ∧
      2 ^ H - 2 ^ (H - L) <
        DyadicRankF2f3.mass H (F.vertices.map (fun v => subtreeLevel F v - L)) := by
  let M := (F.vertices.map (fun v => 2 ^ (H - (subtreeLevel F v - L)))).sum
  have cap := strict_euler_cap F L q hL (by omega) root_identity euler_cap
  have comparisons := actual_gap_bounds F nd L H cap ranks
  have positive : 0 < eulerNum F.vertices :=
    Nat.lt_of_lt_of_le (List.prod_pos_iff_forall_pos_nat.mpr F.positive) (eulerLower _)
  have below : M < 2 ^ H :=
    scaled_mass_lt M _ _ H L (eulerLower _) cap comparisons.1
  have near : 2 ^ H - 2 ^ (H - L) < M :=
    scaled_mass_near_strict M _ _ H L positive (eulerLower _) level
      (threshold_cross_strict F L q hL hq root_identity euler_cap) comparisons.2
  simpa only [DyadicRankF2f3.mass, List.map_map, Function.comp_def, M] using And.intro below near

end SupplierDyadic08fc
