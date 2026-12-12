import SupplierDyadic08fc.TailSuffix

/-! Independent expected types for the actual supplier-subtree suffix bounds.
Session: sess-20261211-2258-08fc. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupplierDyadic08fc.TailSuffixContract

open Erdos1052.SplitForestDyadic

theorem vertex_power {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) :
    let T := DyadicRankF2f3.subtree F nd decreases v hv
    v ≤ 2 ^ (T.vertices.map b).sum :=
  SupplierDyadic08fc.subtree_vertex_le_power F nd decreases v hv

theorem suffix_power {b : Nat → Nat}
    (F : OrdinaryForest b (fun _ => 0)) (nd : F.vertices.Nodup)
    (decreases : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, q < p)
    (v : Nat) (hv : v ∈ F.vertices) (pre tail : List Nat)
    (arrange : F.vertices.Perm (pre ++ v :: tail))
    (earlier : ∀ p ∈ pre, v < p) :
    let T := DyadicRankF2f3.subtree F nd decreases v hv
    2 ^ (T.vertices.map b).sum * tail.prod ≤ (v + 1) * eulerNum tail :=
  SupplierDyadic08fc.subtree_suffix_power_bound F nd decreases v hv pre tail arrange earlier

end SupplierDyadic08fc.TailSuffixContract
