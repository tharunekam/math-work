import SpokeCovered2_7Physical
import SpokeCovered2_8Physical
import SpokeCovered2_9Physical
import SpokeCovered2_10Physical
import SpokeCovered2_11Physical
import SpokeCovered2_12Physical
import SpokeCovered2_13Physical
import SpokeCovered2_14Physical
import SpokeCovered2_16Physical
import SpokeCovered2_18Physical
import SpokeCovered2_20Physical
import SpokeCovered2_24Physical
import SpokeCovered2_30Physical
import SpokeCovered4_13Physical
import SpokeCovered4_14Physical
import SpokeCovered4_15Physical
import SpokeCovered4_16Physical
import SpokeCovered4_18Physical
import SpokeCovered4_20Physical
import SpokeCovered4_22Physical
import SpokeCovered4_24Physical
import SpokeCovered4_30Physical

namespace Erdos132.FiniteExceptionalSpokeLengths
open ObserverHoleNormalization

theorem lower2 {m : ℕ} (order : m∈TwoMissingOrders.orders) {z w p : ℂ} (prim : IsPrimitiveRoot z m) (wu : ‖w‖=1)
    (away : w^(2*m)≠1) (nc : p≠0) (oc : ‖p‖≠1) : 2≤(newLengths m z w p).card := by
  simp only [TwoMissingOrders.orders,List.mem_cons,List.not_mem_nil,or_false] at order
  rcases order with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SpokeCovered2_7Physical.lower prim wu away nc oc
  · exact SpokeCovered2_8Physical.lower prim wu away nc oc
  · exact SpokeCovered2_9Physical.lower prim wu away nc oc
  · exact SpokeCovered2_10Physical.lower prim wu away nc oc
  · exact SpokeCovered2_11Physical.lower prim wu away nc oc
  · exact SpokeCovered2_12Physical.lower prim wu away nc oc
  · exact SpokeCovered2_13Physical.lower prim wu away nc oc
  · exact SpokeCovered2_14Physical.lower prim wu away nc oc
  · exact SpokeCovered2_16Physical.lower prim wu away nc oc
  · exact SpokeCovered2_18Physical.lower prim wu away nc oc
  · exact SpokeCovered2_20Physical.lower prim wu away nc oc
  · exact SpokeCovered2_24Physical.lower prim wu away nc oc
  · exact SpokeCovered2_30Physical.lower prim wu away nc oc
theorem lower3 {m : ℕ} (order : m∈FourMissingGrid.orders) {z w p : ℂ} (prim : IsPrimitiveRoot z m) (wu : ‖w‖=1)
    (away : w^(2*m)≠1) (nc : p≠0) (oc : ‖p‖≠1) : 3≤(newLengths m z w p).card := by
  simp only [FourMissingGrid.orders,List.mem_cons,List.not_mem_nil,or_false] at order
  rcases order with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SpokeCovered4_13Physical.lower prim wu away nc oc
  · exact SpokeCovered4_14Physical.lower prim wu away nc oc
  · exact SpokeCovered4_15Physical.lower prim wu away nc oc
  · exact SpokeCovered4_16Physical.lower prim wu away nc oc
  · exact SpokeCovered4_18Physical.lower prim wu away nc oc
  · exact SpokeCovered4_20Physical.lower prim wu away nc oc
  · exact SpokeCovered4_22Physical.lower prim wu away nc oc
  · exact SpokeCovered4_24Physical.lower prim wu away nc oc
  · exact SpokeCovered4_30Physical.lower prim wu away nc oc

end Erdos132.FiniteExceptionalSpokeLengths
#print axioms Erdos132.FiniteExceptionalSpokeLengths.lower2
#print axioms Erdos132.FiniteExceptionalSpokeLengths.lower3
