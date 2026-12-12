import SupplierDyadic08fc.Normalization

/-!
Independent explicit type contracts for the seven component-normalization
exports. The Euler numerator is expanded to its actual list product. These
contracts do not assert a canonical free-component construction or any mass
hypothesis. Session sess-20261211-2258-08fc; original mathematics W154.
-/

namespace SupplierDyadic08fcContract

open Erdos1052.SplitForestDyadic

theorem total_binary {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod) :
    (F.vertices.map bin).sum = L * (q - 1) :=
  SupplierDyadic08fc.total_binary F L q hL hq root_identity euler_cap

theorem normalized_cross {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod) :
    (2 ^ (L * q) + 1) * (F.vertices.map Nat.succ).prod =
      2 ^ (L * (q - 1)) * (2 ^ L + 1) * F.vertices.prod :=
  SupplierDyadic08fc.normalized_cross F L q hL hq root_identity euler_cap

theorem strict_euler_cap {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod) :
    2 ^ L * (F.vertices.map Nat.succ).prod < (2 ^ L + 1) * F.vertices.prod :=
  SupplierDyadic08fc.strict_euler_cap F L q hL hq root_identity euler_cap

theorem vertex_gt_one {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod)
    (v : Nat) (member : v ∈ F.vertices) : 1 < v :=
  SupplierDyadic08fc.vertex_gt_one F euler_cap v member

theorem vertex_gt_level {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod)
    (v : Nat) (member : v ∈ F.vertices) : 2 ^ L < v :=
  SupplierDyadic08fc.vertex_gt_level F L q hL hq root_identity euler_cap v member

theorem threshold_cross {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod) :
    (2 ^ L) ^ 2 * F.vertices.prod ≤
      ((2 ^ L) ^ 2 - 2 ^ L + 1) * (F.vertices.map Nat.succ).prod :=
  SupplierDyadic08fc.threshold_cross F L q hL hq root_identity euler_cap

theorem threshold_cross_strict {bin : Nat → Nat} (F : OrdinaryForest bin (fun _ => 0))
    (L q : Nat) (hL : 2 ≤ L) (hq : 5 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod) :
    (2 ^ L) ^ 2 * F.vertices.prod <
      ((2 ^ L) ^ 2 - 2 ^ L + 1) * (F.vertices.map Nat.succ).prod :=
  SupplierDyadic08fc.threshold_cross_strict F L q hL hq root_identity euler_cap

end SupplierDyadic08fcContract

#print axioms SupplierDyadic08fc.total_binary
#print axioms SupplierDyadic08fc.normalized_cross
#print axioms SupplierDyadic08fc.strict_euler_cap
#print axioms SupplierDyadic08fc.vertex_gt_one
#print axioms SupplierDyadic08fc.vertex_gt_level
#print axioms SupplierDyadic08fc.threshold_cross
#print axioms SupplierDyadic08fc.threshold_cross_strict
#print axioms SupplierDyadic08fcContract.total_binary
#print axioms SupplierDyadic08fcContract.normalized_cross
#print axioms SupplierDyadic08fcContract.strict_euler_cap
#print axioms SupplierDyadic08fcContract.vertex_gt_one
#print axioms SupplierDyadic08fcContract.vertex_gt_level
#print axioms SupplierDyadic08fcContract.threshold_cross
#print axioms SupplierDyadic08fcContract.threshold_cross_strict
