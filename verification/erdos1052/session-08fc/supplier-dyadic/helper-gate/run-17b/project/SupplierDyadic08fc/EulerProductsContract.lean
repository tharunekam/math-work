import SupplierDyadic08fc.EulerProducts

/-! Independent expected types for the supplier Euler-product expansion.
Session: sess-20261211-2258-08fc. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupplierDyadic08fc.EulerProductsContract

open Erdos1052.SplitForestDyadic

theorem gap_step (v : Nat) (xs : List Nat) :
    eulerNum (v :: xs) - (v :: xs).prod =
      xs.prod + (v + 1) * (eulerNum xs - xs.prod) :=
  SupplierDyadic08fc.euler_gap_cons v xs

theorem linear_bound (xs : List Nat) :
    SupplierDyadic08fc.linear xs ≤ eulerNum xs - xs.prod :=
  SupplierDyadic08fc.linear_le_gap xs

theorem weighted_linear (xs : List Nat) (w : Nat → Nat) (D : Nat)
    (bounded : ∀ v ∈ xs, w v * v ≤ D) :
    (xs.map w).sum * xs.prod ≤ D * SupplierDyadic08fc.linear xs :=
  SupplierDyadic08fc.weighted_prod_le_linear xs w D bounded

theorem weighted_excess (xs : List Nat) (w : Nat → Nat) (D : Nat)
    (bounded : ∀ v ∈ xs, w v * v ≤ D) :
    (xs.map w).sum * xs.prod ≤ D * (eulerNum xs - xs.prod) :=
  SupplierDyadic08fc.weighted_prod_le_gap xs w D bounded

theorem telescoping (xs : List Nat) (w : Nat → Nat) (D : Nat)
    (bounded : SupplierDyadic08fc.TailBound D w xs) :
    D * (eulerNum xs - xs.prod) ≤ eulerNum xs * (xs.map w).sum :=
  SupplierDyadic08fc.gap_le_weighted_euler xs w D bounded

end SupplierDyadic08fc.EulerProductsContract
