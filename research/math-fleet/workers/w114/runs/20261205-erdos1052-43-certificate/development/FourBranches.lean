import MathFleet.W114.FirstRows

/-! Complete derivations below the 71, 103, 113 and 127 successors of 43. -/

open Finset

namespace MathFleet.W114


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_44_103_0_1073741824_19_31_43_71_103
    (h0 : Derives 43 127 0 137438953472 {19, 31, 43, 71, 103, 127})
    : Derives 44 103 0 1073741824 {19, 31, 43, 71, 103} := by
  apply derive_row (z := 128) (H := 512) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else if f = 71 then 118988 else 65665 : ℚ) / 16777216))) (rate := (65665 : ℚ) / 16777216)
    (rows := {State.mk 127 0 137438953472 {19, 31, 43, 71, 103, 127}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_singleton] at hs
    subst s
    exact h0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_43_127_0_137438953472_19_31_43_71_103_127
    (h0 : Derives 42 151 0 1099511627776 {31, 43, 71, 103, 127, 151})
    : Derives 43 127 0 137438953472 {19, 31, 43, 71, 103, 127} := by
  apply derive_row (z := 152) (H := 608) (e := 13)
    (cost := (fun f => ((if f = 19 then 55371 else if f = 71 then 118988 else 55280 : ℚ) / 16777216))) (rate := (55280 : ℚ) / 16777216)
    (rows := {State.mk 151 0 1099511627776 {31, 43, 71, 103, 127, 151}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_singleton] at hs
    subst s
    exact h0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_42_151_0_1099511627776_31_43_71_103_127_151
    : Derives 42 151 0 1099511627776 {31, 43, 71, 103, 127, 151} := by
  apply derive_row (z := 152) (H := 1216) (e := 13)
    (cost := (fun f => ((if f = 31 then 33894 else if f = 71 then 118988 else if f = 103 then 40821 else 27617 : ℚ) / 16777216))) (rate := (27617 : ℚ) / 16777216)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_44_127_0_17179869184_13_19_31_43_71_127
    : Derives 44 127 0 17179869184 {13, 19, 31, 43, 71, 127} := by
  apply derive_row (z := 128) (H := 1024) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else if f = 31 then 33894 else if f = 71 then 118988 else 32801 : ℚ) / 16777216))) (rate := (32801 : ℚ) / 16777216)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_44_113_1_268435456_31_43_103_113
    : Derives 44 113 1 268435456 {31, 43, 103, 113} := by
  apply derive_row (z := 114) (H := 1824) (e := 7)
    (cost := (fun f => ((if f = 31 then 33894 else if f = 103 then 40821 else 18407 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_44_127_2_17179869184_19_31_43_103_127
    (h0 : Derives 43 151 2 137438953472 {31, 43, 103, 127, 151})
    : Derives 44 127 2 17179869184 {19, 31, 43, 103, 127} := by
  apply derive_row (z := 152) (H := 608) (e := 13)
    (cost := (fun f => ((if f = 19 then 55371 else 55280 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := {State.mk 151 2 137438953472 {31, 43, 103, 127, 151}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_singleton] at hs
    subst s
    exact h0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_43_151_2_137438953472_31_43_103_127_151
    : Derives 43 151 2 137438953472 {31, 43, 103, 127, 151} := by
  apply derive_row (z := 152) (H := 1216) (e := 13)
    (cost := (fun f => ((if f = 31 then 33894 else if f = 103 then 40821 else 27617 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

theorem closed_42_151_0_1099511627776_31_43_71_103_127_151 : Derives 42 151 0 1099511627776 {31, 43, 71, 103, 127, 151} :=
  row_42_151_0_1099511627776_31_43_71_103_127_151

theorem closed_43_127_0_137438953472_19_31_43_71_103_127 : Derives 43 127 0 137438953472 {19, 31, 43, 71, 103, 127} :=
  row_43_127_0_137438953472_19_31_43_71_103_127 closed_42_151_0_1099511627776_31_43_71_103_127_151

theorem closed_43_151_2_137438953472_31_43_103_127_151 : Derives 43 151 2 137438953472 {31, 43, 103, 127, 151} :=
  row_43_151_2_137438953472_31_43_103_127_151

theorem closed_44_103_0_1073741824_19_31_43_71_103 : Derives 44 103 0 1073741824 {19, 31, 43, 71, 103} :=
  row_44_103_0_1073741824_19_31_43_71_103 closed_43_127_0_137438953472_19_31_43_71_103_127

theorem closed_44_127_0_17179869184_13_19_31_43_71_127 : Derives 44 127 0 17179869184 {13, 19, 31, 43, 71, 127} :=
  row_44_127_0_17179869184_13_19_31_43_71_127

theorem closed_44_113_1_268435456_31_43_103_113 : Derives 44 113 1 268435456 {31, 43, 103, 113} :=
  row_44_113_1_268435456_31_43_103_113

theorem closed_44_127_2_17179869184_19_31_43_103_127 : Derives 44 127 2 17179869184 {19, 31, 43, 103, 127} :=
  row_44_127_2_17179869184_19_31_43_103_127 closed_43_151_2_137438953472_31_43_103_127_151

theorem closed_45_71_0_134217728_13_19_31_43_71 : Derives 45 71 0 134217728 {13, 19, 31, 43, 71} :=
  row_45_71_0_134217728_13_19_31_43_71 closed_44_103_0_1073741824_19_31_43_71_103 closed_44_127_0_17179869184_13_19_31_43_71_127

theorem closed_45_103_2_134217728_19_31_43_103 : Derives 45 103 2 134217728 {19, 31, 43, 103} :=
  row_45_103_2_134217728_19_31_43_103 closed_44_113_1_268435456_31_43_103_113 closed_44_127_2_17179869184_19_31_43_103_127

theorem closed_45_113_1_33554432_13_31_43_113 : Derives 45 113 1 33554432 {13, 31, 43, 113} :=
  row_45_113_1_33554432_13_31_43_113

theorem closed_45_127_2_2147483648_13_19_31_43_127 : Derives 45 127 2 2147483648 {13, 19, 31, 43, 127} :=
  row_45_127_2_2147483648_13_19_31_43_127

end MathFleet.W114
