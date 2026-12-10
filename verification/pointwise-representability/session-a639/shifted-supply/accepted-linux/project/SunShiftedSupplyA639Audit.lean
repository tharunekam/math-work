prelude
import SunShiftedSupplyA639Contract

/-!
# Named type and axiom reports for translated Sun windows
-/

#check @_root_.SunPrimeOrder062e.mul_pow_eq_mul_pow_iff_mod
#print axioms _root_.SunPrimeOrder062e.mul_pow_eq_mul_pow_iff_mod
#check @_root_.SunPrimeOrder062e.mul_pow_eq_iff_residue
#print axioms _root_.SunPrimeOrder062e.mul_pow_eq_iff_residue
#check @_root_.SunPrimeOrder062e.mul_pow_eq_empty_or_unique_residue
#print axioms _root_.SunPrimeOrder062e.mul_pow_eq_empty_or_unique_residue
#check @_root_.SunPrimeOrder062e.natCast_isUnit_of_prime_not_dvd
#print axioms _root_.SunPrimeOrder062e.natCast_isUnit_of_prime_not_dvd
#check @_root_.SunPrimeOrder062e.orderOf_pos_of_prime_not_dvd
#print axioms _root_.SunPrimeOrder062e.orderOf_pos_of_prime_not_dvd
#check @_root_.SunPrimeOrder062e.prime_badExponent_iff_residue
#print axioms _root_.SunPrimeOrder062e.prime_badExponent_iff_residue
#check @_root_.SunPrimeOrder062e.prime_badExponent_empty_or_unique_residue
#print axioms _root_.SunPrimeOrder062e.prime_badExponent_empty_or_unique_residue
#check @_root_.SunPrimeOrderData062e.rows_sound
#print axioms _root_.SunPrimeOrderData062e.rows_sound
#check @_root_.SunPrimeOrderData062e.rows_length
#print axioms _root_.SunPrimeOrderData062e.rows_length
#check @_root_.SunPrimeOrderData062e.rows_complete
#print axioms _root_.SunPrimeOrderData062e.rows_complete
#check @_root_.SunPrimeOrderData062e.prime_order_table
#print axioms _root_.SunPrimeOrderData062e.prime_order_table
#check @_root_.SunPrimeOrderBridge062e.row_not_dvd_nine
#print axioms _root_.SunPrimeOrderBridge062e.row_not_dvd_nine
#check @_root_.SunPrimeOrderBridge062e.row_not_dvd_coefficient
#print axioms _root_.SunPrimeOrderBridge062e.row_not_dvd_coefficient
#check @_root_.SunPrimeOrderBridge062e.row_order_positive
#print axioms _root_.SunPrimeOrderBridge062e.row_order_positive
#check @_root_.SunPrimeOrderBridge062e.row_bad_empty_or_unique_residue
#print axioms _root_.SunPrimeOrderBridge062e.row_bad_empty_or_unique_residue
#check @_root_.SunPrimeOrderBridge062e.exists_forbidden_family
#print axioms _root_.SunPrimeOrderBridge062e.exists_forbidden_family
#check @_root_.SunPrimeOrderBridge062e.exists_total_forbidden_family
#print axioms _root_.SunPrimeOrderBridge062e.exists_total_forbidden_family
#check @_root_.SunPrimeOrderBridge062e.exists_total_safe_family
#print axioms _root_.SunPrimeOrderBridge062e.exists_total_safe_family
#check @_root_.SunPrimeOrderApplication062e.dvd_residual_iff_bad
#print axioms _root_.SunPrimeOrderApplication062e.dvd_residual_iff_bad
#check @_root_.SunPrimeOrderApplication062e.unshift_class
#print axioms _root_.SunPrimeOrderApplication062e.unshift_class
#check @_root_.SunPrimeOrderApplication062e.exists_residual_sieve
#print axioms _root_.SunPrimeOrderApplication062e.exists_residual_sieve
#check @_root_.SunPrimeOrderApplication062e.counted_positive_residuals
#print axioms _root_.SunPrimeOrderApplication062e.counted_positive_residuals
#check @_root_.SunSieveWindows.escape_window
#print axioms _root_.SunSieveWindows.escape_window
#check @_root_.SunSieveWindows.two_columns
#print axioms _root_.SunSieveWindows.two_columns
#check @_root_.SunParitySieve.scaled_escape
#print axioms _root_.SunParitySieve.scaled_escape
#check @_root_.SunParitySieve.two_columns
#print axioms _root_.SunParitySieve.two_columns
#check @_root_.PrimitiveSelector.exactPowerStep
#print axioms _root_.PrimitiveSelector.exactPowerStep
#check @_root_.PrimitiveSelector.shiftedOrderStep
#print axioms _root_.PrimitiveSelector.shiftedOrderStep
#check @_root_.PrimitiveSelector.primeShiftedOrderStep
#print axioms _root_.PrimitiveSelector.primeShiftedOrderStep
#check @_root_.SunOffsetInjection.order_divides
#print axioms _root_.SunOffsetInjection.order_divides
#check @_root_.SunOffsetInjection.exponent_injective
#print axioms _root_.SunOffsetInjection.exponent_injective
#check @_root_.SunOffsetInjection.offset_injective
#print axioms _root_.SunOffsetInjection.offset_injective
#check @_root_.SunParitySieve.count_of_injective_offsets
#print axioms _root_.SunParitySieve.count_of_injective_offsets
#check @_root_.SunParitySieve.scaled_injective
#print axioms _root_.SunParitySieve.scaled_injective
#check @_root_.SunParitySieve.parity_six_square
#print axioms _root_.SunParitySieve.parity_six_square
#check @_root_.SunThreeColumnsA639.column_lt
#print axioms _root_.SunThreeColumnsA639.column_lt
#check @_root_.SunThreeColumnsA639.columns_nodup
#print axioms _root_.SunThreeColumnsA639.columns_nodup
#check @_root_.SunThreeColumnsA639.columns_length
#print axioms _root_.SunThreeColumnsA639.columns_length
#check @_root_.SunThreeColumnsA639.residual_mod
#print axioms _root_.SunThreeColumnsA639.residual_mod
#check @_root_.SunThreeColumnsA639.column_safe
#print axioms _root_.SunThreeColumnsA639.column_safe
#check @_root_.SunThreeColumnsA639.uniform_columns
#print axioms _root_.SunThreeColumnsA639.uniform_columns
#check @_root_.SunRepeatedPeriodsA62e.pick
#print axioms _root_.SunRepeatedPeriodsA62e.pick
#check @_root_.SunRepeatedPeriodsA62e.translated_column
#print axioms _root_.SunRepeatedPeriodsA62e.translated_column
#check @_root_.SunRepeatedPeriodsA62e.split_block
#print axioms _root_.SunRepeatedPeriodsA62e.split_block
#check @_root_.SunRepeatedPeriodsA62e.rectangle
#print axioms _root_.SunRepeatedPeriodsA62e.rectangle
#check @_root_.SunRepeatedPeriodsA62e.enough_width
#print axioms _root_.SunRepeatedPeriodsA62e.enough_width
#check @_root_.SunRepeatedPeriodsA62e.repeated
#print axioms _root_.SunRepeatedPeriodsA62e.repeated
#check @_root_.SunRepeatedPeriodsA62e.square
#print axioms _root_.SunRepeatedPeriodsA62e.square
#check @_root_.SunRepeatedPeriodsA62e.triple
#print axioms _root_.SunRepeatedPeriodsA62e.triple
#check @_root_.SunWideColumnsA62e.rows
#print axioms _root_.SunWideColumnsA62e.rows
#check @_root_.SunWideColumnsA62e.trim
#print axioms _root_.SunWideColumnsA62e.trim
#check @_root_.SunWideColumnsA62e.height
#print axioms _root_.SunWideColumnsA62e.height
#check @_root_.SunWideColumnsA62e.width
#print axioms _root_.SunWideColumnsA62e.width
#check @_root_.SunWideColumnsA62e.wide_rectangle
#print axioms _root_.SunWideColumnsA62e.wide_rectangle
#check @_root_.SunWideColumnsA62e.wide
#print axioms _root_.SunWideColumnsA62e.wide
#check @_root_.SunShiftedSupplyA639.supply
#print axioms _root_.SunShiftedSupplyA639.supply
#check @_root_.SunShiftedSupplyA639.triple_set
#print axioms _root_.SunShiftedSupplyA639.triple_set
#check @_root_.SunShiftedSupplyA639.wide_set
#print axioms _root_.SunShiftedSupplyA639.wide_set
#check @_root_.SunShiftedSupplyA639Contract.supply
#print axioms _root_.SunShiftedSupplyA639Contract.supply
#check @_root_.SunShiftedSupplyA639Contract.triple_set
#print axioms _root_.SunShiftedSupplyA639Contract.triple_set
#check @_root_.SunShiftedSupplyA639Contract.wide_set
#print axioms _root_.SunShiftedSupplyA639Contract.wide_set
