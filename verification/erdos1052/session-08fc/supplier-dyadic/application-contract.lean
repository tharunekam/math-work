import SupplierDyadic08fc.Application

/-! Independent expected types for the actual free-component product bounds.
Session: sess-20261211-2258-08fc. These contracts expose no mass, rank, height,
row or subtree inequality hypothesis. The original structural premises remain.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupplierDyadic08fc.ApplicationContract

open Erdos1052.SplitForestDyadic

theorem quadratic_product {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ (L * L + DyadicRankF2f3.triangle L - 1) < F.vertices.prod :=
  SupplierDyadic08fc.free_component_quadratic_product F nd L q hL hq root_identity euler_cap

theorem strict_quadratic_product {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 5 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ (L * L + DyadicRankF2f3.triangle (L + 1) - 1) < F.vertices.prod :=
  SupplierDyadic08fc.free_component_quadratic_product_strict F nd L q hL hq root_identity euler_cap

theorem three_halves_product {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod) :
    2 ^ (3 * L * L / 2) < F.vertices.prod :=
  SupplierDyadic08fc.free_component_three_halves_product F nd L q hL hq root_identity euler_cap

theorem quadratic_ambient {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (n : Nat) (n_positive : 0 < n) (divides : F.vertices.prod ∣ n) :
    2 ^ (L * L + DyadicRankF2f3.triangle L - 1) < n :=
  SupplierDyadic08fc.free_component_quadratic_ambient F nd L q hL hq
    root_identity euler_cap n n_positive divides

theorem large_level_ambient {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (L q : Nat) (large : 200000000000 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : eulerNum F.vertices < 2 * F.vertices.prod)
    (n : Nat) (n_positive : 0 < n) (divides : F.vertices.prod ∣ n) :
    2 ^ 60000000000000000000000 < n :=
  SupplierDyadic08fc.free_component_large_level_ambient F nd L q large hq
    root_identity euler_cap n n_positive divides

end SupplierDyadic08fc.ApplicationContract
