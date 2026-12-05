import MathFleet.W114.OneStep

/-! The six successors of the 43-case root and their exact rational charges. -/

open Finset

namespace MathFleet.W114


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_46_43_2_16777216_13_19_31_43
    (h0 : Derives 45 47 1 268435456 {13, 19, 31, 43, 47})
    (h1 : Derives 45 61 2 33554432 {13, 19, 43, 61})
    (h2 : Derives 45 71 0 134217728 {13, 19, 31, 43, 71})
    (h3 : Derives 45 103 2 134217728 {19, 31, 43, 103})
    (h4 : Derives 45 113 1 33554432 {13, 31, 43, 113})
    (h5 : Derives 45 127 2 2147483648 {13, 19, 31, 43, 127})
    : Derives 46 43 2 16777216 {13, 19, 31, 43} := by
  apply derive_row (z := 128) (H := 512) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else 65665 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := {State.mk 47 1 268435456 {13, 19, 31, 43, 47}, State.mk 61 2 33554432 {13, 19, 43, 61}, State.mk 71 0 134217728 {13, 19, 31, 43, 71}, State.mk 103 2 134217728 {19, 31, 43, 103}, State.mk 113 1 33554432 {13, 31, 43, 113}, State.mk 127 2 2147483648 {13, 19, 31, 43, 127}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_47_1_268435456_13_19_31_43_47
    (h0 : Derives 44 61 1 536870912 {13, 19, 43, 47, 61})
    (h1 : Derives 44 103 1 2147483648 {19, 31, 43, 47, 103})
    (h2 : Derives 44 113 0 536870912 {13, 31, 43, 47, 113})
    (h3 : Derives 44 127 1 34359738368 {13, 19, 31, 43, 47, 127})
    : Derives 45 47 1 268435456 {13, 19, 31, 43, 47} := by
  apply derive_row (z := 128) (H := 1024) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else if f = 31 then 33894 else if f = 47 then 44740 else 32801 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := {State.mk 61 1 536870912 {13, 19, 43, 47, 61}, State.mk 103 1 2147483648 {19, 31, 43, 47, 103}, State.mk 113 0 536870912 {13, 31, 43, 47, 113}, State.mk 127 1 34359738368 {13, 19, 31, 43, 47, 127}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_61_2_33554432_13_19_43_61
    (h0 : Derives 44 71 0 268435456 {13, 19, 43, 61, 71})
    (h1 : Derives 44 103 2 268435456 {19, 43, 61, 103})
    (h2 : Derives 44 113 1 67108864 {13, 43, 61, 113})
    (h3 : Derives 44 127 2 4294967296 {13, 19, 43, 61, 127})
    (h4 : Derives 44 151 2 268435456 {13, 43, 61, 151})
    : Derives 45 61 2 33554432 {13, 19, 43, 61} := by
  apply derive_row (z := 152) (H := 608) (e := 13)
    (cost := (fun f => ((if f = 19 then 55371 else if f = 61 then 69043 else 55280 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := {State.mk 71 0 268435456 {13, 19, 43, 61, 71}, State.mk 103 2 268435456 {19, 43, 61, 103}, State.mk 113 1 67108864 {13, 43, 61, 113}, State.mk 127 2 4294967296 {13, 19, 43, 61, 127}, State.mk 151 2 268435456 {13, 43, 61, 151}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_71_0_134217728_13_19_31_43_71
    (h0 : Derives 44 103 0 1073741824 {19, 31, 43, 71, 103})
    (h1 : Derives 44 127 0 17179869184 {13, 19, 31, 43, 71, 127})
    : Derives 45 71 0 134217728 {13, 19, 31, 43, 71} := by
  apply derive_row (z := 128) (H := 512) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else if f = 71 then 118988 else 65665 : ℚ) / 16777216))) (rate := (65665 : ℚ) / 16777216)
    (rows := {State.mk 103 0 1073741824 {19, 31, 43, 71, 103}, State.mk 127 0 17179869184 {13, 19, 31, 43, 71, 127}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact h0
    · exact h1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_103_2_134217728_19_31_43_103
    (h0 : Derives 44 113 1 268435456 {31, 43, 103, 113})
    (h1 : Derives 44 127 2 17179869184 {19, 31, 43, 103, 127})
    : Derives 45 103 2 134217728 {19, 31, 43, 103} := by
  apply derive_row (z := 128) (H := 512) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else 65665 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := {State.mk 113 1 268435456 {31, 43, 103, 113}, State.mk 127 2 17179869184 {19, 31, 43, 103, 127}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact h0
    · exact h1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_113_1_33554432_13_31_43_113
    : Derives 45 113 1 33554432 {13, 31, 43, 113} := by
  apply derive_row (z := 114) (H := 912) (e := 7)
    (cost := (fun _ => ((36833 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_127_2_2147483648_13_19_31_43_127
    : Derives 45 127 2 2147483648 {13, 19, 31, 43, 127} := by
  apply derive_row (z := 128) (H := 1024) (e := 13)
    (cost := (fun f => ((if f = 19 then 223697 else if f = 31 then 33894 else 32801 : ℚ) / 16777216))) (rate := (176603 : ℚ) / 16777216)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

end MathFleet.W114
