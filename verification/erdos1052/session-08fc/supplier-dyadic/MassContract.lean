import SupplierDyadic08fc.Mass

/-!
Independent semantic contracts for the actual forest mass bridge. The subtree
exponent is expanded to the binary sum over the original reachable-vertex
filter, the Euler numerator to its original list product, and both mass
conclusions to their explicit finite sums. No abstract rank function, suffix
inequality or desired mass premise is substituted.

Session sess-20261211-2258-08fc; original argument W154; subtree construction
sess-20261211-2242-f2f3 and all inherited forest contributors.
-/

namespace SupplierDyadic08fcContract

open Erdos1052.SplitForestDyadic

theorem free_component_rank {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L q : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod)
    (v : Nat) (hv : v ∈ F.vertices) :
    L < ((F.vertices.filter (fun p => @decide
      (Reached F.vertices [v] F.children p) (Classical.propDecidable _))).map b).sum ∧
      2 ^ (2 * L + (((F.vertices.filter (fun p => @decide
        (Reached F.vertices [v] F.children p) (Classical.propDecidable _))).map b).sum - L)) <
        v * (2 ^ L + 1) := by
  simpa only [SupplierDyadic08fc.subtreeLevel] using
    SupplierDyadic08fc.free_component_rank F nd L q hL hq root_identity euler_cap v hv

theorem free_component_mass {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L q H : Nat) (hL : 2 ≤ L) (hq : 3 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod)
    (level : L ≤ H)
    (ranks : ∀ v ∈ F.vertices, ((F.vertices.filter (fun p => @decide
      (Reached F.vertices [v] F.children p) (Classical.propDecidable _))).map b).sum - L ≤ H) :
    (F.vertices.map (fun v => 2 ^ (H -
      (((F.vertices.filter (fun p => @decide (Reached F.vertices [v] F.children p)
        (Classical.propDecidable _))).map b).sum - L)))).sum < 2 ^ H ∧
      2 ^ H - 2 ^ (H - L) ≤ (F.vertices.map (fun v => 2 ^ (H -
        (((F.vertices.filter (fun p => @decide (Reached F.vertices [v] F.children p)
          (Classical.propDecidable _))).map b).sum - L)))).sum := by
  have checked := SupplierDyadic08fc.free_component_mass F nd L q H hL hq
    root_identity euler_cap level ranks
  simpa only [SupplierDyadic08fc.subtreeLevel, DyadicRankF2f3.mass,
    List.map_map, Function.comp_def] using checked

theorem free_component_mass_strict {b : Nat → Nat} (F : OrdinaryForest b (fun _ => 0))
    (nd : F.vertices.Nodup) (L q H : Nat) (hL : 2 ≤ L) (hq : 5 ≤ q)
    (root_identity : F.roots.prod * (2 ^ L + 1) = 2 ^ (L * q) + 1)
    (euler_cap : (F.vertices.map Nat.succ).prod < 2 * F.vertices.prod)
    (level : L ≤ H)
    (ranks : ∀ v ∈ F.vertices, ((F.vertices.filter (fun p => @decide
      (Reached F.vertices [v] F.children p) (Classical.propDecidable _))).map b).sum - L ≤ H) :
    (F.vertices.map (fun v => 2 ^ (H -
      (((F.vertices.filter (fun p => @decide (Reached F.vertices [v] F.children p)
        (Classical.propDecidable _))).map b).sum - L)))).sum < 2 ^ H ∧
      2 ^ H - 2 ^ (H - L) < (F.vertices.map (fun v => 2 ^ (H -
        (((F.vertices.filter (fun p => @decide (Reached F.vertices [v] F.children p)
          (Classical.propDecidable _))).map b).sum - L)))).sum := by
  have checked := SupplierDyadic08fc.free_component_mass_strict F nd L q H hL hq
    root_identity euler_cap level ranks
  simpa only [SupplierDyadic08fc.subtreeLevel, DyadicRankF2f3.mass,
    List.map_map, Function.comp_def] using checked

end SupplierDyadic08fcContract

#print axioms SupplierDyadic08fc.free_component_rank
#print axioms SupplierDyadic08fc.free_component_mass
#print axioms SupplierDyadic08fc.free_component_mass_strict
#print axioms SupplierDyadic08fcContract.free_component_rank
#print axioms SupplierDyadic08fcContract.free_component_mass
#print axioms SupplierDyadic08fcContract.free_component_mass_strict
