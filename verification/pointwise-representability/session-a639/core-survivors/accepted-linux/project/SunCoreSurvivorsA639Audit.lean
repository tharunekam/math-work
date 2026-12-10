prelude
import SunCoreSurvivorsA639Contract

/-!
# Named type and axiom reports for the actual Sun core seeds and dependencies
-/

#check @_root_.SunDigitPeelingA639.mem_surviving
#print axioms _root_.SunDigitPeelingA639.mem_surviving
#check @_root_.SunDigitPeelingA639.countP_le_one_of_unique
#print axioms _root_.SunDigitPeelingA639.countP_le_one_of_unique
#check @_root_.SunDigitPeelingA639.blocked_count_le
#print axioms _root_.SunDigitPeelingA639.blocked_count_le
#check @_root_.SunDigitPeelingA639.surviving_length_lower
#print axioms _root_.SunDigitPeelingA639.surviving_length_lower
#check @_root_.SunDigitPeelingA639.surviving_nodup
#print axioms _root_.SunDigitPeelingA639.surviving_nodup
#check @_root_.SunDigitPeelingA639.digit_survivors_bound
#print axioms _root_.SunDigitPeelingA639.digit_survivors_bound
#check @_root_.SunDigitPeelingA639.digit_survivor_exists
#print axioms _root_.SunDigitPeelingA639.digit_survivor_exists
#check @_root_.SunDigitPeelingA639.extensions_count
#print axioms _root_.SunDigitPeelingA639.extensions_count
#check @_root_.SunDigitPeelingA639.extensions_nodup
#print axioms _root_.SunDigitPeelingA639.extensions_nodup
#check @_root_.SunDigitPeelingCompositionA639.blocked_count_le_sum
#print axioms _root_.SunDigitPeelingCompositionA639.blocked_count_le_sum
#check @_root_.SunDigitPeelingCompositionA639.surviving_length_lower_sum
#print axioms _root_.SunDigitPeelingCompositionA639.surviving_length_lower_sum
#check @_root_.SunDigitPeelingCompositionA639.survivor_exists_of_sum_lt
#print axioms _root_.SunDigitPeelingCompositionA639.survivor_exists_of_sum_lt
#check @_root_.SunDigitPeelingCompositionA639.advance_count
#print axioms _root_.SunDigitPeelingCompositionA639.advance_count
#check @_root_.SunDigitPeelingCompositionA639.advance_nodup
#print axioms _root_.SunDigitPeelingCompositionA639.advance_nodup
#check @_root_.SunDigitPeelingCompositionA639.mem_advance
#print axioms _root_.SunDigitPeelingCompositionA639.mem_advance
#check @_root_.SunDigitPeelingCompositionA639.complete_count
#print axioms _root_.SunDigitPeelingCompositionA639.complete_count
#check @_root_.SunDigitPeelingCompositionA639.complete_nodup
#print axioms _root_.SunDigitPeelingCompositionA639.complete_nodup
#check @_root_.SunDigitPeelingCompositionA639.mem_complete
#print axioms _root_.SunDigitPeelingCompositionA639.mem_complete
#check @_root_.SunCoreCapacityA639.coordinate_ratio
#print axioms _root_.SunCoreCapacityA639.coordinate_ratio
#check @_root_.SunCoreCapacityA639.product_mono
#print axioms _root_.SunCoreCapacityA639.product_mono
#check @_root_.SunCoreCapacityA639.product_positive
#print axioms _root_.SunCoreCapacityA639.product_positive
#check @_root_.SunCoreCapacityA639.product_ratio
#print axioms _root_.SunCoreCapacityA639.product_ratio
#check @_root_.SunCoreCapacityA639.grid_length
#print axioms _root_.SunCoreCapacityA639.grid_length
#check @_root_.SunCoreCapacityA639.grid_vector_length
#print axioms _root_.SunCoreCapacityA639.grid_vector_length
#check @_root_.SunCoreCapacityA639.grid_nodup
#print axioms _root_.SunCoreCapacityA639.grid_nodup
#check @_root_.SunCoreCapacityA639.rectangle_count
#print axioms _root_.SunCoreCapacityA639.rectangle_count
#check @_root_.SunCoreCapacityA639.rectangle_ratio
#print axioms _root_.SunCoreCapacityA639.rectangle_ratio
#check @_root_.SunCoreCapacityA639.scaled_sum_bound
#print axioms _root_.SunCoreCapacityA639.scaled_sum_bound
#check @_root_.SunCoreCapacityA639.normalized_survivor_exists
#print axioms _root_.SunCoreCapacityA639.normalized_survivor_exists
#check @_root_.SunCoreCapacityA639.normalized_survivor_count
#print axioms _root_.SunCoreCapacityA639.normalized_survivor_count
#check @_root_.SunCoreCapacityA639.cartesian_survivor_count
#print axioms _root_.SunCoreCapacityA639.cartesian_survivor_count
#check @_root_.SunCoreCapacityA639.cartesian_survivor_exists
#print axioms _root_.SunCoreCapacityA639.cartesian_survivor_exists
#check @_root_.SunPeelingCertificateA639.checkSegment_append
#print axioms _root_.SunPeelingCertificateA639.checkSegment_append
#check @_root_.SunPeelingCertificateA639.peeling_verified
#print axioms _root_.SunPeelingCertificateA639.peeling_verified
#check @_root_.SunPeelingCertificateA639.table_sizes
#print axioms _root_.SunPeelingCertificateA639.table_sizes
#check @_root_.SunPeelingCertificateA639.digit_budgets
#print axioms _root_.SunPeelingCertificateA639.digit_budgets
#check @_root_.SunPeelingCertificateA639.every_digit_has_spare
#print axioms _root_.SunPeelingCertificateA639.every_digit_has_spare
#check @_root_.SunPeelingCertificateA639.exact_charge_total
#print axioms _root_.SunPeelingCertificateA639.exact_charge_total
#check @_root_.SunPeelingCertificateA639.exact_period
#print axioms _root_.SunPeelingCertificateA639.exact_period
#check @_root_.SunPeelingCertificateA639.core_period
#print axioms _root_.SunPeelingCertificateA639.core_period
#check @_root_.SunPeelingCertificateA639.all_table_moduli_divide
#print axioms _root_.SunPeelingCertificateA639.all_table_moduli_divide
#check @_root_.SunPeelingCertificateA639.core_moduli_divide
#print axioms _root_.SunPeelingCertificateA639.core_moduli_divide
#check @_root_.SunPeelingCertificateA639.exact_axis_lower_bounds
#print axioms _root_.SunPeelingCertificateA639.exact_axis_lower_bounds
#check @_root_.SunPeelingCertificateA639.core_budget_identity
#print axioms _root_.SunPeelingCertificateA639.core_budget_identity
#check @_root_.SunPeelingCertificateA639.core_budget_strict
#print axioms _root_.SunPeelingCertificateA639.core_budget_strict
#check @_root_.SunPeelingCertificateA639.exact_restoration_factor
#print axioms _root_.SunPeelingCertificateA639.exact_restoration_factor
#check @_root_.SunPeelingCertificateA639.positive_bound
#print axioms _root_.SunPeelingCertificateA639.positive_bound
#check @_root_.SunCoreAxesA62e.residueFiber_card
#print axioms _root_.SunCoreAxesA62e.residueFiber_card
#check @_root_.SunCoreAxesA62e.residueFiber_card_le_of_subset
#print axioms _root_.SunCoreAxesA62e.residueFiber_card_le_of_subset
#check @_root_.SunCoreAxesA62e.mem_axisSurvivors
#print axioms _root_.SunCoreAxesA62e.mem_axisSurvivors
#check @_root_.SunCoreAxesA62e.axisSurvivors_subset_range
#print axioms _root_.SunCoreAxesA62e.axisSurvivors_subset_range
#check @_root_.SunCoreAxesA62e.axisSurvivors_card_lower
#print axioms _root_.SunCoreAxesA62e.axisSurvivors_card_lower
#check @_root_.SunCoreAxesA62e.axisSurvivors_fiber_card_le
#print axioms _root_.SunCoreAxesA62e.axisSurvivors_fiber_card_le
#check @_root_.SunCoreAxesA62e.coreAxis81_card_lower
#print axioms _root_.SunCoreAxesA62e.coreAxis81_card_lower
#check @_root_.SunCoreAxesA62e.coreAxis25_card_lower
#print axioms _root_.SunCoreAxesA62e.coreAxis25_card_lower
#check @_root_.SunCoreAxesA62e.coreAxis7_card_lower
#print axioms _root_.SunCoreAxesA62e.coreAxis7_card_lower
#check @_root_.SunCoreAxesA62e.coreAxis11_card_lower
#print axioms _root_.SunCoreAxesA62e.coreAxis11_card_lower
#check @_root_.SunCoreAxesA62e.coreAxis13_card
#print axioms _root_.SunCoreAxesA62e.coreAxis13_card
#check @_root_.SunCoreAxesA62e.mem_coreAxis81
#print axioms _root_.SunCoreAxesA62e.mem_coreAxis81
#check @_root_.SunCoreAxesA62e.mem_coreAxis25
#print axioms _root_.SunCoreAxesA62e.mem_coreAxis25
#check @_root_.SunCoreAxesA62e.mem_coreAxis7
#print axioms _root_.SunCoreAxesA62e.mem_coreAxis7
#check @_root_.SunCoreAxesA62e.mem_coreAxis11
#print axioms _root_.SunCoreAxesA62e.mem_coreAxis11
#check @_root_.SunCoreAxesA62e.mem_coreAxis13
#print axioms _root_.SunCoreAxesA62e.mem_coreAxis13
#check @_root_.SunCoreAxesA62e.all_core_axis_bounds
#print axioms _root_.SunCoreAxesA62e.all_core_axis_bounds
#check @_root_.SunCoreCRTA62e.residues_injective
#print axioms _root_.SunCoreCRTA62e.residues_injective
#check @_root_.SunCoreCRTA62e.residues_surjective
#print axioms _root_.SunCoreCRTA62e.residues_surjective
#check @_root_.SunCoreCRTA62e.crtEquiv_apply
#print axioms _root_.SunCoreCRTA62e.crtEquiv_apply
#check @_root_.SunCoreCRTA62e.residues_realize
#print axioms _root_.SunCoreCRTA62e.residues_realize
#check @_root_.SunCoreCRTA62e.realize_residues
#print axioms _root_.SunCoreCRTA62e.realize_residues
#check @_root_.SunCoreCRTA62e.realize_injective
#print axioms _root_.SunCoreCRTA62e.realize_injective
#check @_root_.SunCoreCRTA62e.crtEquiv_eq_iff
#print axioms _root_.SunCoreCRTA62e.crtEquiv_eq_iff
#check @_root_.SunCoreCRTA62e.realize_mods
#print axioms _root_.SunCoreCRTA62e.realize_mods
#check @_root_.SunCoreCRTA62e.exists_unique_representative
#print axioms _root_.SunCoreCRTA62e.exists_unique_representative
#check @_root_.SunCoreCRTA62e.mem_survivingRepresentatives
#print axioms _root_.SunCoreCRTA62e.mem_survivingRepresentatives
#check @_root_.SunCoreCRTA62e.survivingRepresentatives_eq_filter
#print axioms _root_.SunCoreCRTA62e.survivingRepresentatives_eq_filter
#check @_root_.SunCoreCRTA62e.card_survivingRepresentatives
#print axioms _root_.SunCoreCRTA62e.card_survivingRepresentatives
#check @_root_.SunCoreCRTA62e.card_filter_residues
#print axioms _root_.SunCoreCRTA62e.card_filter_residues
#check @_root_.SunCoreCRTA62e.gcd_gcd_of_dvd
#print axioms _root_.SunCoreCRTA62e.gcd_gcd_of_dvd
#check @_root_.SunCoreCRTA62e.modEq_gcd_split
#print axioms _root_.SunCoreCRTA62e.modEq_gcd_split
#check @_root_.SunCoreCRTA62e.core_modEq_iff
#print axioms _root_.SunCoreCRTA62e.core_modEq_iff
#check @_root_.SunCoreCRTA62e.core_mod_eq_iff
#print axioms _root_.SunCoreCRTA62e.core_mod_eq_iff
#check @_root_.SunCoreCRTA62e.mod_mod_gcd
#print axioms _root_.SunCoreCRTA62e.mod_mod_gcd
#check @_root_.SunCoreCRTA62e.representative_mod_eq_iff
#print axioms _root_.SunCoreCRTA62e.representative_mod_eq_iff
#check @_root_.SunCoreCRTA62e.filter_survivingRepresentatives_mod_eq
#print axioms _root_.SunCoreCRTA62e.filter_survivingRepresentatives_mod_eq
#check @_root_.SunCoreCRTA62e.card_filter_survivingRepresentatives_mod_eq
#print axioms _root_.SunCoreCRTA62e.card_filter_survivingRepresentatives_mod_eq
#check @_root_.SunCoreLiftA62e.mem_liftToFin
#print axioms _root_.SunCoreLiftA62e.mem_liftToFin
#check @_root_.SunCoreLiftA62e.card_liftToFin
#print axioms _root_.SunCoreLiftA62e.card_liftToFin
#check @_root_.SunCoreLiftA62e.filter_liftToFin
#print axioms _root_.SunCoreLiftA62e.filter_liftToFin
#check @_root_.SunCoreLiftA62e.card_filter_liftToFin
#print axioms _root_.SunCoreLiftA62e.card_filter_liftToFin
#check @_root_.SunCoreLiftA62e.card_filter_liftToFin_le_min
#print axioms _root_.SunCoreLiftA62e.card_filter_liftToFin_le_min
#check @_root_.SunCoreLiftA62e.image_val_liftToFin
#print axioms _root_.SunCoreLiftA62e.image_val_liftToFin
#check @_root_.SunCoreLiftA62e.card_image_val
#print axioms _root_.SunCoreLiftA62e.card_image_val
#check @_root_.SunCoreLiftA62e.countP_toList_eq_card_filter
#print axioms _root_.SunCoreLiftA62e.countP_toList_eq_card_filter
#check @_root_.SunCoreDataBridgeA62e.gcd_axis_weights_checked
#print axioms _root_.SunCoreDataBridgeA62e.gcd_axis_weights_checked
#check @_root_.SunCoreDataBridgeA62e.gcdAxisWeight_eq_axisWeight
#print axioms _root_.SunCoreDataBridgeA62e.gcdAxisWeight_eq_axisWeight
#check @_root_.SunCoreDataBridgeA62e.gcd_weights_checked
#print axioms _root_.SunCoreDataBridgeA62e.gcd_weights_checked
#check @_root_.SunCoreDataBridgeA62e.gcdWeight_eq_mixedWeight
#print axioms _root_.SunCoreDataBridgeA62e.gcdWeight_eq_mixedWeight
#check @_root_.SunCoreDataBridgeA62e.pure_coreRows
#print axioms _root_.SunCoreDataBridgeA62e.pure_coreRows
#check @_root_.SunCoreDataBridgeA62e.gcd_mixed_budget
#print axioms _root_.SunCoreDataBridgeA62e.gcd_mixed_budget
#check @_root_.SunCoreDataBridgeA62e.gcd_mixed_budget_eq_mixedBudget
#print axioms _root_.SunCoreDataBridgeA62e.gcd_mixed_budget_eq_mixedBudget
#check @_root_.SunCoreSurvivorsA639.coreSeeds_nodup
#print axioms _root_.SunCoreSurvivorsA639.coreSeeds_nodup
#check @_root_.SunCoreSurvivorsA639.coreSeeds_length_lower
#print axioms _root_.SunCoreSurvivorsA639.coreSeeds_length_lower
#check @_root_.SunCoreSurvivorsA639.coreSeeds_safe
#print axioms _root_.SunCoreSurvivorsA639.coreSeeds_safe
#check @_root_.SunCoreSurvivorsA639Contract.seeds_nodup
#print axioms _root_.SunCoreSurvivorsA639Contract.seeds_nodup
#check @_root_.SunCoreSurvivorsA639Contract.seeds_length_lower
#print axioms _root_.SunCoreSurvivorsA639Contract.seeds_length_lower
#check @_root_.SunCoreSurvivorsA639Contract.seeds_safe
#print axioms _root_.SunCoreSurvivorsA639Contract.seeds_safe
