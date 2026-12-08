prelude
import IndependentOrderAggregate
import IndependentOrderLogic
import ExtendedSeed53

/-! Complete order data for all 263 original level-18 seed pairs. -/
namespace ExtendedSeed53OrderData
open L18IndependentOrders

set_option maxRecDepth 20000 in
private theorem original_rows : rows = ExtendedSeed53.seeds := by decide +kernel

theorem order_data {d q : Nat} (mem : (d,q) ∈ ExtendedSeed53.seeds) :
    (0 < d ∧ 2 < q) ∧ 53^(524288*d) % q = 1 ∧
      ∀ v, v ∣ d → v < d → 53^(524288*v) % q ≠ 1 :=
  verified (List.all_eq_true.mp all_checked (d,q) (original_rows.symm ▸ mem))

end ExtendedSeed53OrderData
