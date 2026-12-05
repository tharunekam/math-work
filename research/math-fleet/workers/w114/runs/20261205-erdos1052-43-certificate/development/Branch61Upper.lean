import MathFleet.W114.Branch61Zero

/-! The positive-three boundary and the complete 43 to 61 derivation. -/

open Finset

namespace MathFleet.W114.Branch61Upper


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_45_61_2_33554432_13_19_43_61
    (h0 : Derives 44 71 0 268435456 {13, 19, 43, 61, 71})
    (h1 : Derives 44 103 2 268435456 {19, 43, 61, 103})
    (h2 : Derives 44 113 1 67108864 {13, 43, 61, 113})
    (h3 : Derives 44 127 2 4294967296 {13, 19, 43, 61, 127})
    : Derives 45 61 2 33554432 {13, 19, 43, 61} := by
  apply derive_row (z := 128) (H := 21904) (e := 13)
    (cost := (fun f => ((if f = 19 then 3579140 else if f = 43 then 97578 else if f = 61 then 1104673 else 383490 : ℚ) / 268435456))) (rate := (2825637 : ℚ) / 268435456)
    (rows := {State.mk 71 0 268435456 {13, 19, 43, 61, 71}, State.mk 103 2 268435456 {19, 43, 61, 103}, State.mk 113 1 67108864 {13, 43, 61, 113}, State.mk 127 2 4294967296 {13, 19, 43, 61, 127}})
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
theorem row_44_127_2_4294967296_13_19_43_61_127
    (h0 : Derives 43 151 2 34359738368 {13, 43, 61, 127, 151})
    : Derives 44 127 2 4294967296 {13, 19, 43, 61, 127} := by
  apply derive_row (z := 152) (H := 30701) (e := 13)
    (cost := (fun f => ((if f = 19 then 885926 else if f = 43 then 97578 else if f = 61 then 1104673 else if f = 127 then 17488 else 383490 : ℚ) / 268435456))) (rate := (2825637 : ℚ) / 268435456)
    (rows := {State.mk 151 2 34359738368 {13, 43, 61, 127, 151}})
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
theorem row_43_151_2_34359738368_13_43_61_127_151
    (h0 : Derives 42 191 1 2199023255552 {13, 43, 61, 127, 151, 191})
    : Derives 43 151 2 34359738368 {13, 43, 61, 127, 151} := by
  apply derive_row (z := 192) (H := 37992) (e := 13)
    (cost := (fun f => ((if f = 43 then 1376675 else if f = 61 then 2209346 else if f = 127 then 28264 else if f = 151 then 222307 else 646055 : ℚ) / 536870912))) (rate := (2817629 : ℚ) / 536870912)
    (rows := {State.mk 191 1 2199023255552 {13, 43, 61, 127, 151, 191}})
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
theorem row_42_191_1_2199023255552_13_43_61_127_151_191
    : Derives 42 191 1 2199023255552 {13, 43, 61, 127, 151, 191} := by
  apply derive_row (z := 192) (H := 46847) (e := 13)
    (cost := (fun f => ((if f = 13 then 646055 else if f = 43 then 316080 else if f = 61 then 2209346 else if f = 151 then 222307 else 22921 : ℚ) / 536870912))) (rate := (3878224 : ℚ) / 536870912)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_44_113_1_67108864_13_43_61_113
    (h0 : Derives 43 127 1 8589934592 {13, 43, 61, 113, 127})
    : Derives 44 113 1 67108864 {13, 43, 61, 113} := by
  apply derive_row (z := 128) (H := 23690) (e := 13)
    (cost := (fun f => ((if f = 43 then 97578 else if f = 61 then 1104673 else if f = 113 then 22664 else 383490 : ℚ) / 268435456))) (rate := (2825637 : ℚ) / 268435456)
    (rows := {State.mk 127 1 8589934592 {13, 43, 61, 113, 127}})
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
theorem row_43_127_1_8589934592_13_43_61_113_127
    : Derives 43 127 1 8589934592 {13, 43, 61, 113, 127} := by
  apply derive_row (z := 128) (H := 36129) (e := 13)
    (cost := (fun f => ((if f = 43 then 195155 else if f = 61 then 2209346 else if f = 113 then 37121 else if f = 127 then 29721 else 766980 : ℚ) / 536870912))) (rate := (5651273 : ℚ) / 536870912)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_44_103_2_268435456_19_43_61_103
    (h0 : Derives 43 113 1 536870912 {43, 61, 103, 113})
    (h1 : Derives 43 127 2 34359738368 {19, 43, 61, 103, 127})
    (h2 : Derives 43 151 2 2147483648 {43, 61, 103, 151})
    : Derives 44 103 2 268435456 {19, 43, 61, 103} := by
  apply derive_row (z := 152) (H := 28359) (e := 13)
    (cost := (fun f => ((if f = 43 then 195155 else if f = 61 then 2209346 else if f = 103 then 1306256 else 1771852 : ℚ) / 536870912))) (rate := (5651273 : ℚ) / 536870912)
    (rows := {State.mk 113 1 536870912 {43, 61, 103, 113}, State.mk 127 2 34359738368 {19, 43, 61, 103, 127}, State.mk 151 2 2147483648 {43, 61, 103, 151}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_43_151_2_2147483648_43_61_103_151
    (h0 : Derives 42 191 1 137438953472 {43, 61, 103, 151, 191})
    : Derives 43 151 2 2147483648 {43, 61, 103, 151} := by
  apply derive_row (z := 192) (H := 35582) (e := 13)
    (cost := (fun f => ((if f = 61 then 2209346 else if f = 103 then 1306256 else if f = 151 then 222307 else 1383461 : ℚ) / 536870912))) (rate := (2810843 : ℚ) / 536870912)
    (rows := {State.mk 191 1 137438953472 {43, 61, 103, 151, 191}})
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
theorem row_42_191_1_137438953472_43_61_103_151_191
    : Derives 42 191 1 137438953472 {43, 61, 103, 151, 191} := by
  apply derive_row (z := 192) (H := 44626) (e := 13)
    (cost := (fun f => ((if f = 61 then 2209346 else if f = 103 then 1306256 else if f = 151 then 222307 else if f = 191 then 24062 else 195155 : ℚ) / 536870912))) (rate := (3999149 : ℚ) / 536870912)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_43_127_2_34359738368_19_43_61_103_127
    (h0 : Derives 42 151 2 274877906944 {43, 61, 103, 127, 151})
    (h1 : Derives 42 191 1 2199023255552 {19, 43, 61, 103, 127, 191})
    : Derives 43 127 2 34359738368 {19, 43, 61, 103, 127} := by
  apply derive_row (z := 192) (H := 42721) (e := 13)
    (cost := (fun f => ((if f = 43 then 1215085 else if f = 61 then 2209346 else if f = 103 then 1306256 else if f = 127 then 25135 else 1771852 : ℚ) / 536870912))) (rate := (2979219 : ℚ) / 536870912)
    (rows := {State.mk 151 2 274877906944 {43, 61, 103, 127, 151}, State.mk 191 1 2199023255552 {19, 43, 61, 103, 127, 191}})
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
theorem row_42_191_1_2199023255552_19_43_61_103_127_191
    : Derives 42 191 1 2199023255552 {19, 43, 61, 103, 127, 191} := by
  apply derive_row (z := 192) (H := 54296) (e := 13)
    (cost := (fun f => ((if f = 19 then 1771852 else if f = 43 then 195155 else if f = 61 then 2209346 else if f = 103 then 1306256 else 19777 : ℚ) / 536870912))) (rate := (3999149 : ℚ) / 536870912)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_42_151_2_274877906944_43_61_103_127_151
    (h0 : Derives 41 191 1 17592186044416 {43, 61, 103, 127, 151, 191})
    (h1 : Derives 41 257 1 549755813888 {61, 103, 127, 151, 257})
    (h2 : Derives 41 383 1 35184372088832 {43, 61, 103, 127, 151, 383})
    : Derives 42 151 2 274877906944 {43, 61, 103, 127, 151} := by
  apply derive_row (z := 384) (H := 58495) (e := 13)
    (cost := (fun f => ((if f = 61 then 2209346 else if f = 103 then 1306256 else if f = 127 then 565506 else if f = 151 then 222307 else 195155 : ℚ) / 536870912))) (rate := (847313 : ℚ) / 536870912)
    (rows := {State.mk 191 1 17592186044416 {43, 61, 103, 127, 151, 191}, State.mk 257 1 549755813888 {61, 103, 127, 151, 257}, State.mk 383 1 35184372088832 {43, 61, 103, 127, 151, 383}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_41_383_1_35184372088832_43_61_103_127_151_383
    : Derives 41 383 1 35184372088832 {43, 61, 103, 127, 151, 383} := by
  apply derive_row (z := 384) (H := 68538) (e := 13)
    (cost := (fun f => ((if f = 61 then 4418691 else if f = 103 then 2612511 else if f = 127 then 31334 else if f = 151 then 444614 else if f = 383 then 1403585 else 390310 : ℚ) / 1073741824))) (rate := (2794303 : ℚ) / 1073741824)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_41_257_1_549755813888_61_103_127_151_257
    : Derives 41 257 1 549755813888 {61, 103, 127, 151, 257} := by
  apply derive_row (z := 258) (H := 65483) (e := 13)
    (cost := (fun f => ((if f = 103 then 2612511 else if f = 127 then 32796 else if f = 151 then 444614 else if f = 257 then 522503 else 4418691 : ℚ) / 1073741824))) (rate := (5621685 : ℚ) / 1073741824)
    (rows := ∅)
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem row_41_191_1_17592186044416_43_61_103_127_151_191
    (h0 : Derives 40 257 0 35184372088832 {61, 103, 127, 151, 191, 257})
    (h1 : Derives 40 383 0 2251799813685248 {43, 61, 103, 127, 151, 191, 383})
    : Derives 41 191 1 17592186044416 {43, 61, 103, 127, 151, 191} := by
  apply derive_row (z := 384) (H := 82834) (e := 13)
    (cost := (fun f => ((if f = 43 then 390310 else if f = 61 then 4418691 else if f = 103 then 2612511 else if f = 151 then 444614 else 25926 : ℚ) / 1073741824))) (rate := (2799711 : ℚ) / 1073741824)
    (rows := {State.mk 257 0 35184372088832 {61, 103, 127, 151, 191, 257}, State.mk 383 0 2251799813685248 {43, 61, 103, 127, 151, 191, 383}})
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
theorem row_43_113_1_536870912_43_61_103_113
    (h0 : Derives 42 127 1 68719476736 {43, 61, 103, 113, 127})
    : Derives 43 113 1 536870912 {43, 61, 103, 113} := by
  apply derive_row (z := 128) (H := 33355) (e := 13)
    (cost := (fun f => ((if f = 61 then 2209346 else if f = 103 then 1306256 else if f = 113 then 37121 else 195155 : ℚ) / 536870912))) (rate := (5651273 : ℚ) / 536870912)
    (rows := {State.mk 127 1 68719476736 {43, 61, 103, 113, 127}})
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
theorem row_42_127_1_68719476736_43_61_103_113_127
    (h0 : Derives 41 191 0 4398046511104 {43, 61, 103, 113, 127, 191})
    : Derives 42 127 1 68719476736 {43, 61, 103, 113, 127} := by
  apply derive_row (z := 192) (H := 58439) (e := 13)
    (cost := (fun f => ((if f = 61 then 4418691 else if f = 103 then 2612511 else if f = 113 then 74241 else if f = 127 then 36749 else 390310 : ℚ) / 1073741824))) (rate := (7998298 : ℚ) / 1073741824)
    (rows := {State.mk 191 0 4398046511104 {43, 61, 103, 113, 127, 191}})
  · dsimp only [Bounds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · dsimp only [Edges]
    first | decide +kernel | (simp only [Finset.mem_insert, Finset.mem_singleton, State.mk.injEq] <;> decide +kernel)
  · intro s hs
    simp only [Finset.mem_singleton] at hs
    subst s
    exact h0

theorem closed_41_383_1_35184372088832_43_61_103_127_151_383 : Derives 41 383 1 35184372088832 {43, 61, 103, 127, 151, 383} :=
  row_41_383_1_35184372088832_43_61_103_127_151_383

theorem closed_41_257_1_549755813888_61_103_127_151_257 : Derives 41 257 1 549755813888 {61, 103, 127, 151, 257} :=
  row_41_257_1_549755813888_61_103_127_151_257

theorem closed_41_191_1_17592186044416_43_61_103_127_151_191 : Derives 41 191 1 17592186044416 {43, 61, 103, 127, 151, 191} :=
  row_41_191_1_17592186044416_43_61_103_127_151_191 MathFleet.W114.ZeroThree.Branch61.closed_40_257_0_35184372088832_61_103_127_151_191_257 MathFleet.W114.ZeroThree.Branch61.closed_40_383_0_2251799813685248_43_61_103_127_151_191_383

theorem closed_42_191_1_2199023255552_13_43_61_127_151_191 : Derives 42 191 1 2199023255552 {13, 43, 61, 127, 151, 191} :=
  row_42_191_1_2199023255552_13_43_61_127_151_191

theorem closed_42_191_1_137438953472_43_61_103_151_191 : Derives 42 191 1 137438953472 {43, 61, 103, 151, 191} :=
  row_42_191_1_137438953472_43_61_103_151_191

theorem closed_42_191_1_2199023255552_19_43_61_103_127_191 : Derives 42 191 1 2199023255552 {19, 43, 61, 103, 127, 191} :=
  row_42_191_1_2199023255552_19_43_61_103_127_191

theorem closed_42_151_2_274877906944_43_61_103_127_151 : Derives 42 151 2 274877906944 {43, 61, 103, 127, 151} :=
  row_42_151_2_274877906944_43_61_103_127_151 closed_41_191_1_17592186044416_43_61_103_127_151_191 closed_41_257_1_549755813888_61_103_127_151_257 closed_41_383_1_35184372088832_43_61_103_127_151_383

theorem closed_42_127_1_68719476736_43_61_103_113_127 : Derives 42 127 1 68719476736 {43, 61, 103, 113, 127} :=
  row_42_127_1_68719476736_43_61_103_113_127 MathFleet.W114.ZeroThree.Branch61.closed_41_191_0_4398046511104_43_61_103_113_127_191

theorem closed_43_151_2_34359738368_13_43_61_127_151 : Derives 43 151 2 34359738368 {13, 43, 61, 127, 151} :=
  row_43_151_2_34359738368_13_43_61_127_151 closed_42_191_1_2199023255552_13_43_61_127_151_191

theorem closed_43_127_1_8589934592_13_43_61_113_127 : Derives 43 127 1 8589934592 {13, 43, 61, 113, 127} :=
  row_43_127_1_8589934592_13_43_61_113_127

theorem closed_43_151_2_2147483648_43_61_103_151 : Derives 43 151 2 2147483648 {43, 61, 103, 151} :=
  row_43_151_2_2147483648_43_61_103_151 closed_42_191_1_137438953472_43_61_103_151_191

theorem closed_43_127_2_34359738368_19_43_61_103_127 : Derives 43 127 2 34359738368 {19, 43, 61, 103, 127} :=
  row_43_127_2_34359738368_19_43_61_103_127 closed_42_151_2_274877906944_43_61_103_127_151 closed_42_191_1_2199023255552_19_43_61_103_127_191

theorem closed_43_113_1_536870912_43_61_103_113 : Derives 43 113 1 536870912 {43, 61, 103, 113} :=
  row_43_113_1_536870912_43_61_103_113 closed_42_127_1_68719476736_43_61_103_113_127

theorem closed_44_127_2_4294967296_13_19_43_61_127 : Derives 44 127 2 4294967296 {13, 19, 43, 61, 127} :=
  row_44_127_2_4294967296_13_19_43_61_127 closed_43_151_2_34359738368_13_43_61_127_151

theorem closed_44_113_1_67108864_13_43_61_113 : Derives 44 113 1 67108864 {13, 43, 61, 113} :=
  row_44_113_1_67108864_13_43_61_113 closed_43_127_1_8589934592_13_43_61_113_127

theorem closed_44_103_2_268435456_19_43_61_103 : Derives 44 103 2 268435456 {19, 43, 61, 103} :=
  row_44_103_2_268435456_19_43_61_103 closed_43_113_1_536870912_43_61_103_113 closed_43_127_2_34359738368_19_43_61_103_127 closed_43_151_2_2147483648_43_61_103_151

theorem closed_45_61_2_33554432_13_19_43_61 : Derives 45 61 2 33554432 {13, 19, 43, 61} :=
  row_45_61_2_33554432_13_19_43_61 MathFleet.W114.ZeroThree.Branch61.closed_44_71_0_268435456_13_19_43_61_71 closed_44_103_2_268435456_19_43_61_103 closed_44_113_1_67108864_13_43_61_113 closed_44_127_2_4294967296_13_19_43_61_127

end MathFleet.W114.Branch61Upper
