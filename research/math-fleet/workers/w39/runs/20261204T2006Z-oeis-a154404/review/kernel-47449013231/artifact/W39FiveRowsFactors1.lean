import W39FiveRowsData

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev divisor10 : ℕ := 115561554399692896321
theorem factor10 : LiftedRowCover.Factor M divisor10 (10080 * 2) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor11 : ℕ := 1242282047003136549992531013121
theorem factor11 : LiftedRowCover.Factor M divisor11 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor12 : ℕ := 11128427
theorem factor12 : LiftedRowCover.Factor M divisor12 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor13 : ℕ := 5777
theorem factor13 : LiftedRowCover.Factor M divisor13 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor14 : ℕ := 1114577054219521
theorem factor14 : LiftedRowCover.Factor M divisor14 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor15 : ℕ := 1242282009792667284144565908481
theorem factor15 : LiftedRowCover.Factor M divisor15 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor16 : ℕ := 5779
theorem factor16 : LiftedRowCover.Factor M divisor16 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor17 : ℕ := 37216909291681445195521
theorem factor17 : LiftedRowCover.Factor M divisor17 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor18 : ℕ := 37204029240014485013761
theorem factor18 : LiftedRowCover.Factor M divisor18 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide

abbrev divisor19 : ℕ := 1384619064458553704172621480334385341542128641
theorem factor19 : LiftedRowCover.Factor M divisor19 (10080 * 3) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold LiftedRowCover.Returns
  decide


end W39FiveRows
