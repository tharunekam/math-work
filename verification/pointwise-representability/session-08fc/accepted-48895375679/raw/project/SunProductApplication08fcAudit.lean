prelude
import SunProductApplication08fcContract

/-!
# Named type and axiom reports for the complete Sun product application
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
#check @_root_.SunPeelingIteration87e9.positionBad_all_false
#print axioms _root_.SunPeelingIteration87e9.positionBad_all_false
#check @_root_.SunPeelingIteration87e9.positionBad_unique
#print axioms _root_.SunPeelingIteration87e9.positionBad_unique
#check @_root_.SunPeelingIteration87e9.asStage_avoids
#print axioms _root_.SunPeelingIteration87e9.asStage_avoids
#check @_root_.SunPeelingIteration87e9.iterate_nil
#print axioms _root_.SunPeelingIteration87e9.iterate_nil
#check @_root_.SunPeelingIteration87e9.iterate_cons
#print axioms _root_.SunPeelingIteration87e9.iterate_cons
#check @_root_.SunPeelingIteration87e9.restorationFactor_nil
#print axioms _root_.SunPeelingIteration87e9.restorationFactor_nil
#check @_root_.SunPeelingIteration87e9.restorationFactor_cons
#print axioms _root_.SunPeelingIteration87e9.restorationFactor_cons
#check @_root_.SunPeelingIteration87e9.chargedRows_nil
#print axioms _root_.SunPeelingIteration87e9.chargedRows_nil
#check @_root_.SunPeelingIteration87e9.chargedRows_cons
#print axioms _root_.SunPeelingIteration87e9.chargedRows_cons
#check @_root_.SunPeelingIteration87e9.asStage_valid
#print axioms _root_.SunPeelingIteration87e9.asStage_valid
#check @_root_.SunPeelingIteration87e9.mem_extend
#print axioms _root_.SunPeelingIteration87e9.mem_extend
#check @_root_.SunPeelingIteration87e9.extend_nodup
#print axioms _root_.SunPeelingIteration87e9.extend_nodup
#check @_root_.SunPeelingIteration87e9.extend_count
#print axioms _root_.SunPeelingIteration87e9.extend_count
#check @_root_.SunPeelingIteration87e9.iterate_nodup
#print axioms _root_.SunPeelingIteration87e9.iterate_nodup
#check @_root_.SunPeelingIteration87e9.iterate_count_of_uniqueAlong
#print axioms _root_.SunPeelingIteration87e9.iterate_count_of_uniqueAlong
#check @_root_.SunPeelingIteration87e9.uniqueAlong_of_uniform
#print axioms _root_.SunPeelingIteration87e9.uniqueAlong_of_uniform
#check @_root_.SunPeelingIteration87e9.iterate_count
#print axioms _root_.SunPeelingIteration87e9.iterate_count
#check @_root_.SunPeelingIteration87e9.iterate_append
#print axioms _root_.SunPeelingIteration87e9.iterate_append
#check @_root_.SunPeelingIteration87e9.restorationFactor_append
#print axioms _root_.SunPeelingIteration87e9.restorationFactor_append
#check @_root_.SunPeelingIteration87e9.restorationFactor_reverse
#print axioms _root_.SunPeelingIteration87e9.restorationFactor_reverse
#check @_root_.SunPeelingIteration87e9.chargedRows_append
#print axioms _root_.SunPeelingIteration87e9.chargedRows_append
#check @_root_.SunPeelingIteration87e9.mem_chargedRows_iff
#print axioms _root_.SunPeelingIteration87e9.mem_chargedRows_iff
#check @_root_.SunPeelingIteration87e9.countP_chargedRows_reverse
#print axioms _root_.SunPeelingIteration87e9.countP_chargedRows_reverse
#check @_root_.SunPeelingIteration87e9.asStage_trace_iff
#print axioms _root_.SunPeelingIteration87e9.asStage_trace_iff
#check @_root_.SunPeelingIteration87e9.mem_iterate
#print axioms _root_.SunPeelingIteration87e9.mem_iterate
#check @_root_.SunPeelingIteration87e9.trace_length
#print axioms _root_.SunPeelingIteration87e9.trace_length
#check @_root_.SunPeelingIteration87e9.safeRows_append
#print axioms _root_.SunPeelingIteration87e9.safeRows_append
#check @_root_.SunPeelingIteration87e9.iterate_preserves_constraints
#print axioms _root_.SunPeelingIteration87e9.iterate_preserves_constraints
#check @_root_.SunPeelingIteration87e9.restorationFactor_pos
#print axioms _root_.SunPeelingIteration87e9.restorationFactor_pos
#check @_root_.SunPeelingIteration87e9.iterate_has_member
#print axioms _root_.SunPeelingIteration87e9.iterate_has_member
#check @_root_.SunPeelingIteration87e9.iterate_preserves_constraints_of_compatibleAlong
#print axioms _root_.SunPeelingIteration87e9.iterate_preserves_constraints_of_compatibleAlong
#check @_root_.SunPeelingSchedule87e9.charged_remaining_count
#print axioms _root_.SunPeelingSchedule87e9.charged_remaining_count
#check @_root_.SunPeelingSchedule87e9.mem_charged_or_remaining
#print axioms _root_.SunPeelingSchedule87e9.mem_charged_or_remaining
#check @_root_.SunPeelingSchedule87e9.chargedSchedule_steps
#print axioms _root_.SunPeelingSchedule87e9.chargedSchedule_steps
#check @_root_.SunPeelingSchedule87e9.schedule_countP
#print axioms _root_.SunPeelingSchedule87e9.schedule_countP
#check @_root_.SunPeelingSchedule87e9.schedule_mem
#print axioms _root_.SunPeelingSchedule87e9.schedule_mem
#check @_root_.SunPeelingSchedule87e9.checkPeeling_head
#print axioms _root_.SunPeelingSchedule87e9.checkPeeling_head
#check @_root_.SunPeelingSchedule87e9.checkPeeling_finalRows
#print axioms _root_.SunPeelingSchedule87e9.checkPeeling_finalRows
#check @_root_.SunPeelingSchedule87e9.checkPeeling_entry
#print axioms _root_.SunPeelingSchedule87e9.checkPeeling_entry
#check @_root_.SunPeelingSchedule87e9.restorationStages_length
#print axioms _root_.SunPeelingSchedule87e9.restorationStages_length
#check @_root_.SunPeelingSchedule87e9.restoration_charges_countP
#print axioms _root_.SunPeelingSchedule87e9.restoration_charges_countP
#check @_root_.SunPeelingSchedule87e9.restoration_charges_mem
#print axioms _root_.SunPeelingSchedule87e9.restoration_charges_mem
#check @_root_.SunPeelingSchedule87e9.accepted_countP
#print axioms _root_.SunPeelingSchedule87e9.accepted_countP
#check @_root_.SunPeelingSchedule87e9.accepted_coverage
#print axioms _root_.SunPeelingSchedule87e9.accepted_coverage
#check @_root_.SunPeelingSchedule87e9.accepted_stage_budgets
#print axioms _root_.SunPeelingSchedule87e9.accepted_stage_budgets
#check @_root_.SunPeelingSchedule87e9.accepted_factor
#print axioms _root_.SunPeelingSchedule87e9.accepted_factor
#check @_root_.SunPeelingSchedule87e9.concrete_stage_count
#print axioms _root_.SunPeelingSchedule87e9.concrete_stage_count
#check @_root_.SunPeelingSchedule87e9.concrete_factor
#print axioms _root_.SunPeelingSchedule87e9.concrete_factor
#check @_root_.SunPeelingSchedule87e9.concrete_count_bound_of_uniqueAlong
#print axioms _root_.SunPeelingSchedule87e9.concrete_count_bound_of_uniqueAlong
#check @_root_.SunPeelingSchedule87e9.concrete_count_bound
#print axioms _root_.SunPeelingSchedule87e9.concrete_count_bound
#check @_root_.SunPeelingSchedule87e9.concrete_constraints
#print axioms _root_.SunPeelingSchedule87e9.concrete_constraints
#check @_root_.SunPeelingSchedule87e9.certified_restoration
#print axioms _root_.SunPeelingSchedule87e9.certified_restoration
#check @_root_.SunPeelingSchedule87e9.certified_restoration_of_uniqueAlong
#print axioms _root_.SunPeelingSchedule87e9.certified_restoration_of_uniqueAlong
#check @_root_.SunPeelingSchedule87e9.concrete_constraints_of_compatibleAlong
#print axioms _root_.SunPeelingSchedule87e9.concrete_constraints_of_compatibleAlong
#check @_root_.SunPeelingSchedule87e9.certified_restoration_of_reached
#print axioms _root_.SunPeelingSchedule87e9.certified_restoration_of_reached
#check @_root_.SunDigitDecoderA62e.period_eq_base_mul_prod
#print axioms _root_.SunDigitDecoderA62e.period_eq_base_mul_prod
#check @_root_.SunDigitDecoderA62e.valid_nil_iff
#print axioms _root_.SunDigitDecoderA62e.valid_nil_iff
#check @_root_.SunDigitDecoderA62e.valid_singleton
#print axioms _root_.SunDigitDecoderA62e.valid_singleton
#check @_root_.SunDigitDecoderA62e.valid_cons_iff
#print axioms _root_.SunDigitDecoderA62e.valid_cons_iff
#check @_root_.SunDigitDecoderA62e.decode_singleton
#print axioms _root_.SunDigitDecoderA62e.decode_singleton
#check @_root_.SunDigitDecoderA62e.decode_cons
#print axioms _root_.SunDigitDecoderA62e.decode_cons
#check @_root_.SunDigitDecoderA62e.decode_cons_prod
#print axioms _root_.SunDigitDecoderA62e.decode_cons_prod
#check @_root_.SunDigitDecoderA62e.valid_length
#print axioms _root_.SunDigitDecoderA62e.valid_length
#check @_root_.SunDigitDecoderA62e.decode_lt
#print axioms _root_.SunDigitDecoderA62e.decode_lt
#check @_root_.SunDigitDecoderA62e.decode_injective
#print axioms _root_.SunDigitDecoderA62e.decode_injective
#check @_root_.SunDigitDecoderA62e.map_decode_nodup
#print axioms _root_.SunDigitDecoderA62e.map_decode_nodup
#check @_root_.SunDigitDecoderA62e.decoded_list_spec
#print axioms _root_.SunDigitDecoderA62e.decoded_list_spec
#check @_root_.SunDigitDecoderConcreteA62e.lift_remainder
#print axioms _root_.SunDigitDecoderConcreteA62e.lift_remainder
#check @_root_.SunDigitDecoderConcreteA62e.lift_quotient
#print axioms _root_.SunDigitDecoderConcreteA62e.lift_quotient
#check @_root_.SunDigitDecoderConcreteA62e.lift_bound
#print axioms _root_.SunDigitDecoderConcreteA62e.lift_bound
#check @_root_.SunDigitDecoderConcreteA62e.lift_eq
#print axioms _root_.SunDigitDecoderConcreteA62e.lift_eq
#check @_root_.SunDigitDecoderConcreteA62e.valid_decode_lt
#print axioms _root_.SunDigitDecoderConcreteA62e.valid_decode_lt
#check @_root_.SunDigitDecoderConcreteA62e.valid_decode_injective
#print axioms _root_.SunDigitDecoderConcreteA62e.valid_decode_injective
#check @_root_.SunDigitDecoderConcreteA62e.recover_digit_and_tail
#print axioms _root_.SunDigitDecoderConcreteA62e.recover_digit_and_tail
#check @_root_.SunDigitDecoderConcreteA62e.numeric_list_spec
#print axioms _root_.SunDigitDecoderConcreteA62e.numeric_list_spec
#check @_root_.SunDigitArithmeticDataA62e.stepGuard_sound
#print axioms _root_.SunDigitArithmeticDataA62e.stepGuard_sound
#check @_root_.SunDigitArithmeticDataA62e.charged_row_guards
#print axioms _root_.SunDigitArithmeticDataA62e.charged_row_guards
#check @_root_.SunDigitArithmeticDataA62e.uncharged_row_divides
#print axioms _root_.SunDigitArithmeticDataA62e.uncharged_row_divides
#check @_root_.SunDigitArithmeticDataA62e.checkArithmetic_sound
#print axioms _root_.SunDigitArithmeticDataA62e.checkArithmetic_sound
#check @_root_.SunDigitArithmeticDataA62e.checkArithmeticSegment_then
#print axioms _root_.SunDigitArithmeticDataA62e.checkArithmeticSegment_then
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk0_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk0_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk1_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk1_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk2_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk2_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk3_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk3_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk4_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk4_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk5_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk5_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk6_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk6_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk7_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk7_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk8_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk8_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk9_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk9_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk10_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk10_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk11_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk11_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk12_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk12_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk13_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk13_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk14_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk14_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk15_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk15_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk16_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk16_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk17_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk17_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk18_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk18_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk19_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk19_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk20_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk20_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk21_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk21_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk22_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk22_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk23_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk23_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk24_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk24_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk25_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk25_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk26_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk26_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk27_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk27_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_chunk28_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_chunk28_verified
#check @_root_.SunDigitArithmeticDataA62e.arithmetic_verified
#print axioms _root_.SunDigitArithmeticDataA62e.arithmetic_verified
#check @_root_.SunDigitArithmeticDataA62e.original_schedule_eligible
#print axioms _root_.SunDigitArithmeticDataA62e.original_schedule_eligible
#check @_root_.SunPeelingIntegration87e9.UniqueAlong_snoc
#print axioms _root_.SunPeelingIntegration87e9.UniqueAlong_snoc
#check @_root_.SunPeelingIntegration87e9.CompatibleAlong_snoc
#print axioms _root_.SunPeelingIntegration87e9.CompatibleAlong_snoc
#check @_root_.SunPeelingIntegration87e9.eligible_final
#print axioms _root_.SunPeelingIntegration87e9.eligible_final
#check @_root_.SunPeelingIntegration87e9.installed_iff
#print axioms _root_.SunPeelingIntegration87e9.installed_iff
#check @_root_.SunPeelingIntegration87e9.charged_unique
#print axioms _root_.SunPeelingIntegration87e9.charged_unique
#check @_root_.SunPeelingIntegration87e9.retained_divides
#print axioms _root_.SunPeelingIntegration87e9.retained_divides
#check @_root_.SunPeelingIntegration87e9.restore_cons
#print axioms _root_.SunPeelingIntegration87e9.restore_cons
#check @_root_.SunPeelingIntegration87e9.eligible_reached
#print axioms _root_.SunPeelingIntegration87e9.eligible_reached
#check @_root_.SunPeelingIntegration87e9.certified_eligible_restoration
#print axioms _root_.SunPeelingIntegration87e9.certified_eligible_restoration
#check @_root_.SunPeelingIntegration87e9.eligible_decoder_period
#print axioms _root_.SunPeelingIntegration87e9.eligible_decoder_period
#check @_root_.SunPeelingIntegration87e9.restored_histories_valid
#print axioms _root_.SunPeelingIntegration87e9.restored_histories_valid
#check @_root_.SunPeelingIntegration87e9.readAt_suffix
#print axioms _root_.SunPeelingIntegration87e9.readAt_suffix
#check @_root_.SunPeelingIntegration87e9.readAt_aligned
#print axioms _root_.SunPeelingIntegration87e9.readAt_aligned
#check @_root_.SunPeelingIntegration87e9.singleton_seeds_nodup
#print axioms _root_.SunPeelingIntegration87e9.singleton_seeds_nodup
#check @_root_.SunPeelingIntegration87e9.numeric_survivors
#print axioms _root_.SunPeelingIntegration87e9.numeric_survivors
#check @_root_.SunDigitArithmeticA62e.lift_mod_eq
#print axioms _root_.SunDigitArithmeticA62e.lift_mod_eq
#check @_root_.SunDigitArithmeticA62e.lift_avoids_of_avoids
#print axioms _root_.SunDigitArithmeticA62e.lift_avoids_of_avoids
#check @_root_.SunDigitArithmeticA62e.bounded_lift
#print axioms _root_.SunDigitArithmeticA62e.bounded_lift
#check @_root_.SunDigitArithmeticA62e.lift_eq_iff
#print axioms _root_.SunDigitArithmeticA62e.lift_eq_iff
#check @_root_.SunDigitArithmeticA62e.joint_lift_injective
#print axioms _root_.SunDigitArithmeticA62e.joint_lift_injective
#check @_root_.SunDigitArithmeticA62e.finLift_val
#print axioms _root_.SunDigitArithmeticA62e.finLift_val
#check @_root_.SunDigitArithmeticA62e.finLift_injective
#print axioms _root_.SunDigitArithmeticA62e.finLift_injective
#check @_root_.SunDigitArithmeticA62e.digit_eq_of_lift_mod_eq
#print axioms _root_.SunDigitArithmeticA62e.digit_eq_of_lift_mod_eq
#check @_root_.SunDigitArithmeticA62e.digit_residue_injective
#print axioms _root_.SunDigitArithmeticA62e.digit_residue_injective
#check @_root_.SunDigitArithmeticA62e.at_most_one_bad_digit
#print axioms _root_.SunDigitArithmeticA62e.at_most_one_bad_digit
#check @_root_.SunDigitArithmeticA62e.bad_digit_unique_on_range
#print axioms _root_.SunDigitArithmeticA62e.bad_digit_unique_on_range
#check @_root_.SunPrimeOrderData062e.rows_sound
#print axioms _root_.SunPrimeOrderData062e.rows_sound
#check @_root_.SunPrimeOrderData062e.rows_length
#print axioms _root_.SunPrimeOrderData062e.rows_length
#check @_root_.SunPrimeOrderData062e.rows_complete
#print axioms _root_.SunPrimeOrderData062e.rows_complete
#check @_root_.SunPrimeOrderData062e.prime_order_table
#print axioms _root_.SunPrimeOrderData062e.prime_order_table
#check @_root_.SunPrimeTableTransportA639.rows_eq
#print axioms _root_.SunPrimeTableTransportA639.rows_eq
#check @_root_.SunPrimeTableTransportA639.mem_rows_iff
#print axioms _root_.SunPrimeTableTransportA639.mem_rows_iff
#check @_root_.SunPrimeTableTransportA639.avoids_rows_iff
#print axioms _root_.SunPrimeTableTransportA639.avoids_rows_iff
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
#check @_root_.SunColumnResidualsA639.combine_columns
#print axioms _root_.SunColumnResidualsA639.combine_columns
#check @_root_.SunColumnResidualsA639.residual_injective
#print axioms _root_.SunColumnResidualsA639.residual_injective
#check @_root_.SunColumnResidualsA639.distinct_residuals
#print axioms _root_.SunColumnResidualsA639.distinct_residuals
#check @_root_.SunColumnResidualsA639.parity_residuals
#print axioms _root_.SunColumnResidualsA639.parity_residuals
#check @_root_.SunFinitePrimeResidualsA639.counted
#print axioms _root_.SunFinitePrimeResidualsA639.counted
#check @_root_.SunFinitePrimeResidualsA639.finite_prime_residuals
#print axioms _root_.SunFinitePrimeResidualsA639.finite_prime_residuals
#check @_root_.SunFullPeriodA639.restored
#print axioms _root_.SunFullPeriodA639.restored
#check @_root_.SunFullPeriodA639.finite_sieve
#print axioms _root_.SunFullPeriodA639.finite_sieve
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
#check @_root_.SunPrimitiveObstructions.companion
#print axioms _root_.SunPrimitiveObstructions.companion
#check @_root_.SunPrimitiveObstructions.norm_iff_small
#print axioms _root_.SunPrimitiveObstructions.norm_iff_small
#check @_root_.SunSharpResidualA639.large_pair
#print axioms _root_.SunSharpResidualA639.large_pair
#check @_root_.SunSharpResidualA639.norm_below
#print axioms _root_.SunSharpResidualA639.norm_below
#check @_root_.SunSharpResidualA639.sharp
#print axioms _root_.SunSharpResidualA639.sharp
#check @_root_.SunSuppliedWindowsA639.counted
#print axioms _root_.SunSuppliedWindowsA639.counted
#check @_root_.SunSuppliedWindowsA639.triple
#print axioms _root_.SunSuppliedWindowsA639.triple
#check @_root_.SunSuppliedWindowsA639.wide
#print axioms _root_.SunSuppliedWindowsA639.wide
#check @_root_.SunSuppliedWindowsA639.many_obstructions
#print axioms _root_.SunSuppliedWindowsA639.many_obstructions
#check @_root_.SunProductNormA62e.charge_prime
#print axioms _root_.SunProductNormA62e.charge_prime
#check @_root_.SunProductNormA62e.charge
#print axioms _root_.SunProductNormA62e.charge
#check @_root_.SunProductNormA62e.charge_product
#print axioms _root_.SunProductNormA62e.charge_product
#check @_root_.SunProductNormA62e.product_norm
#print axioms _root_.SunProductNormA62e.product_norm
#check @_root_.SunProductApplication08fc.witness_screened
#print axioms _root_.SunProductApplication08fc.witness_screened
#check @_root_.SunProductApplication08fc.witness_norm_represents
#print axioms _root_.SunProductApplication08fc.witness_norm_represents
#check @_root_.SunProductApplication08fc.represents_of_product_certificate
#print axioms _root_.SunProductApplication08fc.represents_of_product_certificate
#check @_root_.SunProductApplication08fc.counterexample_subset_budget
#print axioms _root_.SunProductApplication08fc.counterexample_subset_budget
#check @_root_.SunProductApplication08fc.wide_counterexample_budget
#print axioms _root_.SunProductApplication08fc.wide_counterexample_budget
#check @_root_.SunSuppliedWindowsA639Contract.counted
#print axioms _root_.SunSuppliedWindowsA639Contract.counted
#check @_root_.SunSuppliedWindowsA639Contract.triple
#print axioms _root_.SunSuppliedWindowsA639Contract.triple
#check @_root_.SunSuppliedWindowsA639Contract.wide
#print axioms _root_.SunSuppliedWindowsA639Contract.wide
#check @_root_.SunSuppliedWindowsA639Contract.many_obstructions
#print axioms _root_.SunSuppliedWindowsA639Contract.many_obstructions
#check @_root_.SunProductNormA62eContract.charge
#print axioms _root_.SunProductNormA62eContract.charge
#check @_root_.SunProductNormA62eContract.product_norm
#print axioms _root_.SunProductNormA62eContract.product_norm
#check @_root_.SunProductApplication08fcContract.witness_screened
#print axioms _root_.SunProductApplication08fcContract.witness_screened
#check @_root_.SunProductApplication08fcContract.witness_norm_represents
#print axioms _root_.SunProductApplication08fcContract.witness_norm_represents
#check @_root_.SunProductApplication08fcContract.represents_of_product_certificate
#print axioms _root_.SunProductApplication08fcContract.represents_of_product_certificate
#check @_root_.SunProductApplication08fcContract.counterexample_subset_budget
#print axioms _root_.SunProductApplication08fcContract.counterexample_subset_budget
#check @_root_.SunProductApplication08fcContract.wide_counterexample_budget
#print axioms _root_.SunProductApplication08fcContract.wide_counterexample_budget
