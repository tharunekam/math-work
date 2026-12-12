import SupplierDyadic08fc.Mass
import lemmas.DyadicRankF2f3.Quadratic

/-!
# Quadratic product bounds for an actual free supplier component

The rows below pair each original forest vertex with the binary rank of its
actual descendant subtree. A common denominator is chosen from their finite
sum. All mass and vertex inequalities are then supplied by the proved forest
bridge, rather than being hypotheses of these statements.

Mathematical argument: W154, DYADIC-SUBTREE-TAIL.md. The numerical product and
subtree interfaces are due to sess-20261211-2242-f2f3, and the original ordinary
forest/cancellation contributors retain their credit.
Formalization: sess-20261211-2258-08fc.

The root-product identity and ambient Euler cap remain explicit conditions on
the actual forest. Constructing such a component from a general unitary perfect
integer is a separate unresolved step; no root theorem is claimed here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupplierDyadic08fc

open Erdos1052.SplitForestDyadic

private theorem member_le_sum {xs : List Nat} {a : Nat} (member : a ∈ xs) :
    a ≤ xs.sum := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
      rcases List.mem_cons.mp member with first | rest
      · subst a
        simp only [List.sum_cons]
        omega
      · have bound := ih rest
        simp only [List.sum_cons]
        omega

private noncomputable def componentRows {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (L : Nat) : List (Nat × Nat) :=
  F.vertices.map (fun v => (v, subtreeLevel F v - L))

private noncomputable def componentHeight {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (L : Nat) : Nat :=
  L + (F.vertices.map (fun v => subtreeLevel F v - L)).sum

private theorem height_bounds {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (L : Nat) :
    L ≤ componentHeight F L ∧
      ∀ v ∈ F.vertices, subtreeLevel F v - L ≤ componentHeight F L := by
  constructor
  · simp only [componentHeight]
    omega
  · intro v hv
    have member : subtreeLevel F v - L ∈
        F.vertices.map (fun u => subtreeLevel F u - L) :=
      List.mem_map.mpr ⟨v, hv, rfl⟩
    have bound := member_le_sum member
    simp only [componentHeight]
    omega

private theorem component_ranks {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (L : Nat) :
    (componentRows F L).map Prod.snd =
      F.vertices.map (fun v => subtreeLevel F v - L) := by
  simp only [componentRows, List.map_map, Function.comp_def]

private theorem component_product {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (L : Nat) :
    DyadicRankF2f3.vertexProduct (componentRows F L) = F.vertices.prod := by
  simp [DyadicRankF2f3.vertexProduct, componentRows, List.map_map, Function.comp_def]

private theorem component_vertex_bounds {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    ∀ row ∈ componentRows F L,
      2 ^ (2 * L + row.2) < row.1 * (2 ^ L + 1) := by
  intro row member
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
  exact (free_component_rank F nd L q hL hq root_identity euler_cap v hv).2

/-- The actual free component satisfies the weak-threshold quadratic product
bound, with every numerical mass and rank hypothesis discharged internally. -/
theorem free_component_quadratic_product {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ (L * L + DyadicRankF2f3.triangle L - 1) < F.vertices.prod := by
  let H := componentHeight F L
  have height := height_bounds F L
  have mass := free_component_mass F nd L q H hL hq root_identity euler_cap
    height.1 height.2
  have bound := DyadicRankF2f3.dyadic_quadratic_product (componentRows F L) H L
    hL height.1
    (by rw [component_ranks]; exact mass.1)
    (by rw [component_ranks]; exact mass.2)
    (component_vertex_bounds F nd L q hL hq root_identity euler_cap)
  simpa only [component_product] using bound

/-- Indices at least five provide the strict-threshold extra rank layer. -/
theorem free_component_quadratic_product_strict {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 5 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ (L * L + DyadicRankF2f3.triangle (L + 1) - 1) < F.vertices.prod := by
  let H := componentHeight F L
  have height := height_bounds F L
  have mass := free_component_mass_strict F nd L q H hL hq root_identity euler_cap
    height.1 height.2
  have bound := DyadicRankF2f3.dyadic_quadratic_product_strict (componentRows F L) H L
    hL height.1
    (by rw [component_ranks]; exact mass.1)
    (by rw [component_ranks]; exact mass.2)
    (component_vertex_bounds F nd L q hL (by omega) root_identity euler_cap)
  simpa only [component_product] using bound

/-- The same actual forest has the stated floor-three-halves quadratic bound. -/
theorem free_component_three_halves_product {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ (3 * L * L / 2) < F.vertices.prod :=
  Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (DyadicRankF2f3.quadratic_exponent L hL))
    (free_component_quadratic_product F nd L q hL hq root_identity euler_cap)

/-- Actual product divisibility transfers the component estimate to a positive
ambient integer. No ambient divisibility is inferred from the forest alone. -/
theorem free_component_quadratic_ambient {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (n : Nat) (n_positive : 0 < n) (divides : F.vertices.prod ∣ n) :
    2 ^ (L * L + DyadicRankF2f3.triangle L - 1) < n :=
  Nat.lt_of_lt_of_le
    (free_component_quadratic_product F nd L q hL hq root_identity euler_cap)
    (Nat.le_of_dvd n_positive divides)

/-- A genuine component at the 200-billion level forces the 6·10^22 binary
exponent in any positive ambient multiple of its actual vertex product. -/
theorem free_component_large_level_ambient {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (large : 200000000000 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (n : Nat) (n_positive : 0 < n) (divides : F.vertices.prod ∣ n) :
    2 ^ 60000000000000000000000 < n := by
  have square : 40000000000000000000000 ≤ L * L := Nat.mul_le_mul large large
  have exponent : 60000000000000000000000 ≤ 3 * L * L / 2 := by
    rw [Nat.mul_assoc]
    omega
  have product := free_component_three_halves_product F nd L q (by omega) hq
    root_identity euler_cap
  have monotone : ∀ k : Nat, k ≤ 3 * L * L / 2 → 2 ^ k < n := by
    intro k hk
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (n := 2) (by decide) hk)
      (Nat.lt_of_lt_of_le product (Nat.le_of_dvd n_positive divides))
  exact monotone 60000000000000000000000 exponent

end SupplierDyadic08fc
