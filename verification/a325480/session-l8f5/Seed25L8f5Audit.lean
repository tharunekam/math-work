import Owner36AdaptiveSeed25

/-! Exact seed-25 interfaces, independently restated by session sess-20261211-2248-l8f5.
No LookupSource instance or extra theorem premise is supplied in this audit.
Original proof and certificate authorship remains W9061626. -/

namespace Seed25L8f5Audit
open A325480Modular.AnchorCertificate
open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2

theorem span_00 : Covered 25 0 4 := adaptive_25_span_0_4
#print axioms span_00

theorem span_01 : Covered 25 4 10 := adaptive_25_span_4_10
#print axioms span_01

theorem span_02 : Covered 25 10 13 := adaptive_25_span_10_13
#print axioms span_02

theorem span_03 : Covered 25 13 17 := adaptive_25_span_13_17
#print axioms span_03

theorem span_04 : Covered 25 17 20 := adaptive_25_span_17_20
#print axioms span_04

theorem span_05 : Covered 25 20 23 := adaptive_25_span_20_23
#print axioms span_05

theorem span_06 : Covered 25 23 26 := adaptive_25_span_23_26
#print axioms span_06

theorem span_07 : Covered 25 26 27 := adaptive_25_span_26_27
#print axioms span_07

theorem span_08 : Covered 25 27 28 := adaptive_25_span_27_28
#print axioms span_08

theorem span_09 : Covered 25 28 29 := adaptive_25_span_28_29
#print axioms span_09

theorem span_10 : Covered 25 29 31 := adaptive_25_span_29_31
#print axioms span_10

theorem span_11 : Covered 25 31 33 := adaptive_25_span_31_33
#print axioms span_11

theorem span_12 : Covered 25 33 34 := adaptive_25_span_33_34
#print axioms span_12

theorem span_13 : Covered 25 34 37 := adaptive_25_span_34_37
#print axioms span_13

theorem span_14 : Covered 25 37 39 := adaptive_25_span_37_39
#print axioms span_14

theorem span_15 : Covered 25 39 42 := adaptive_25_span_39_42
#print axioms span_15

theorem span_16 : Covered 25 42 45 := adaptive_25_span_42_45
#print axioms span_16

theorem span_17 : Covered 25 45 48 := adaptive_25_span_45_48
#print axioms span_17

theorem span_18 : Covered 25 48 50 := adaptive_25_span_48_50
#print axioms span_18

theorem span_19 : Covered 25 50 54 := adaptive_25_span_50_54
#print axioms span_19

theorem span_20 : Covered 25 54 58 := adaptive_25_span_54_58
#print axioms span_20

theorem span_21 : Covered 25 58 60 := adaptive_25_span_58_60
#print axioms span_21

theorem span_22 : Covered 25 60 71 := adaptive_25_span_60_71
#print axioms span_22

theorem all_offsets : Covered 25 0 71 := combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (combineBlocks (span_00) span_01) span_02) span_03) span_04) span_05) span_06) span_07) span_08) span_09) span_10) span_11) span_12) span_13) span_14) span_15) span_16) span_17) span_18) span_19) span_20) span_21) span_22
theorem exact_seed : A325480Modular.checkOwnerSeed 36 25 = true := seed_of all_offsets
theorem original_assembly : A325480Modular.checkOwnerSeed 36 25 = true := checkedAdaptiveSeed25
#print axioms all_offsets
#print axioms exact_seed
#print axioms original_assembly
end Seed25L8f5Audit
