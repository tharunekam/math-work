prelude
import SupplierDyadic08fc.NormalizationContract
import SupplierDyadic08fc.EulerProductsContract
import SupplierDyadic08fc.ScaleContract
import SupplierDyadic08fc.TailSuffixContract

/-! Exact named type and axiom audits for the frozen 17 supplier helpers. -/

#check @_root_.SupplierDyadic08fc.total_binary
#print axioms _root_.SupplierDyadic08fc.total_binary
#check @_root_.SupplierDyadic08fc.normalized_cross
#print axioms _root_.SupplierDyadic08fc.normalized_cross
#check @_root_.SupplierDyadic08fc.strict_euler_cap
#print axioms _root_.SupplierDyadic08fc.strict_euler_cap
#check @_root_.SupplierDyadic08fc.vertex_gt_one
#print axioms _root_.SupplierDyadic08fc.vertex_gt_one
#check @_root_.SupplierDyadic08fc.vertex_gt_level
#print axioms _root_.SupplierDyadic08fc.vertex_gt_level
#check @_root_.SupplierDyadic08fc.threshold_cross
#print axioms _root_.SupplierDyadic08fc.threshold_cross
#check @_root_.SupplierDyadic08fc.threshold_cross_strict
#print axioms _root_.SupplierDyadic08fc.threshold_cross_strict
#check @_root_.SupplierDyadic08fc.euler_gap_cons
#print axioms _root_.SupplierDyadic08fc.euler_gap_cons
#check @_root_.SupplierDyadic08fc.linear_le_gap
#print axioms _root_.SupplierDyadic08fc.linear_le_gap
#check @_root_.SupplierDyadic08fc.weighted_prod_le_linear
#print axioms _root_.SupplierDyadic08fc.weighted_prod_le_linear
#check @_root_.SupplierDyadic08fc.weighted_prod_le_gap
#print axioms _root_.SupplierDyadic08fc.weighted_prod_le_gap
#check @_root_.SupplierDyadic08fc.gap_le_weighted_euler
#print axioms _root_.SupplierDyadic08fc.gap_le_weighted_euler
#check @_root_.SupplierDyadic08fc.scaled_mass_lt
#print axioms _root_.SupplierDyadic08fc.scaled_mass_lt
#check @_root_.SupplierDyadic08fc.scaled_mass_near
#print axioms _root_.SupplierDyadic08fc.scaled_mass_near
#check @_root_.SupplierDyadic08fc.scaled_mass_near_strict
#print axioms _root_.SupplierDyadic08fc.scaled_mass_near_strict
#check @_root_.SupplierDyadic08fc.subtree_vertex_le_power
#print axioms _root_.SupplierDyadic08fc.subtree_vertex_le_power
#check @_root_.SupplierDyadic08fc.subtree_suffix_power_bound
#print axioms _root_.SupplierDyadic08fc.subtree_suffix_power_bound
#check @_root_.SupplierDyadic08fcContract.total_binary
#print axioms _root_.SupplierDyadic08fcContract.total_binary
#check @_root_.SupplierDyadic08fcContract.normalized_cross
#print axioms _root_.SupplierDyadic08fcContract.normalized_cross
#check @_root_.SupplierDyadic08fcContract.strict_euler_cap
#print axioms _root_.SupplierDyadic08fcContract.strict_euler_cap
#check @_root_.SupplierDyadic08fcContract.vertex_gt_one
#print axioms _root_.SupplierDyadic08fcContract.vertex_gt_one
#check @_root_.SupplierDyadic08fcContract.vertex_gt_level
#print axioms _root_.SupplierDyadic08fcContract.vertex_gt_level
#check @_root_.SupplierDyadic08fcContract.threshold_cross
#print axioms _root_.SupplierDyadic08fcContract.threshold_cross
#check @_root_.SupplierDyadic08fcContract.threshold_cross_strict
#print axioms _root_.SupplierDyadic08fcContract.threshold_cross_strict
#check @_root_.SupplierDyadic08fc.EulerProductsContract.gap_step
#print axioms _root_.SupplierDyadic08fc.EulerProductsContract.gap_step
#check @_root_.SupplierDyadic08fc.EulerProductsContract.linear_bound
#print axioms _root_.SupplierDyadic08fc.EulerProductsContract.linear_bound
#check @_root_.SupplierDyadic08fc.EulerProductsContract.weighted_linear
#print axioms _root_.SupplierDyadic08fc.EulerProductsContract.weighted_linear
#check @_root_.SupplierDyadic08fc.EulerProductsContract.weighted_excess
#print axioms _root_.SupplierDyadic08fc.EulerProductsContract.weighted_excess
#check @_root_.SupplierDyadic08fc.EulerProductsContract.telescoping
#print axioms _root_.SupplierDyadic08fc.EulerProductsContract.telescoping
#check @_root_.SupplierDyadic08fcContract.scaled_mass_lt
#print axioms _root_.SupplierDyadic08fcContract.scaled_mass_lt
#check @_root_.SupplierDyadic08fcContract.scaled_mass_near
#print axioms _root_.SupplierDyadic08fcContract.scaled_mass_near
#check @_root_.SupplierDyadic08fcContract.scaled_mass_near_strict
#print axioms _root_.SupplierDyadic08fcContract.scaled_mass_near_strict
#check @_root_.SupplierDyadic08fc.TailSuffixContract.vertex_power
#print axioms _root_.SupplierDyadic08fc.TailSuffixContract.vertex_power
#check @_root_.SupplierDyadic08fc.TailSuffixContract.suffix_power
#print axioms _root_.SupplierDyadic08fc.TailSuffixContract.suffix_power
