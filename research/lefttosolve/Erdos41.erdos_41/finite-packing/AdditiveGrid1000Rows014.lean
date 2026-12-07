module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_14 : verifyChunk 14 1=true := by decide +kernel
private theorem step_15 : verifyChunk 15 1=true := by decide +kernel
private theorem step_16 : verifyChunk 16 1=true := by decide +kernel
private theorem step_17 : verifyChunk 17 1=true := by decide +kernel
private theorem step_18 : verifyChunk 18 1=true := by decide +kernel
private theorem step_19 : verifyChunk 19 1=true := by decide +kernel
private theorem step_20 : verifyChunk 20 1=true := by decide +kernel
private theorem step_21 : verifyChunk 21 1=true := by decide +kernel
private theorem step_22 : verifyChunk 22 1=true := by decide +kernel
private theorem step_23 : verifyChunk 23 1=true := by decide +kernel
private theorem step_24 : verifyChunk 24 1=true := by decide +kernel
private theorem step_25 : verifyChunk 25 1=true := by decide +kernel
private theorem step_26 : verifyChunk 26 1=true := by decide +kernel
private theorem step_27 : verifyChunk 27 1=true := by decide +kernel

theorem rows_14 (j : Nat) (lo : 14≤j) (hi : j<28) : rowScore j=(expected j:Int) := by
  by_cases h21 : j<21
  · by_cases h17 : j<17
    · by_cases h15 : j<15
      · exact chunk_at 14 1 step_14 j (by omega) (by omega)
      · by_cases h16 : j<16
        · exact chunk_at 15 1 step_15 j (by omega) (by omega)
        · exact chunk_at 16 1 step_16 j (by omega) (by omega)
    · by_cases h19 : j<19
      · by_cases h18 : j<18
        · exact chunk_at 17 1 step_17 j (by omega) (by omega)
        · exact chunk_at 18 1 step_18 j (by omega) (by omega)
      · by_cases h20 : j<20
        · exact chunk_at 19 1 step_19 j (by omega) (by omega)
        · exact chunk_at 20 1 step_20 j (by omega) (by omega)
  · by_cases h24 : j<24
    · by_cases h22 : j<22
      · exact chunk_at 21 1 step_21 j (by omega) (by omega)
      · by_cases h23 : j<23
        · exact chunk_at 22 1 step_22 j (by omega) (by omega)
        · exact chunk_at 23 1 step_23 j (by omega) (by omega)
    · by_cases h26 : j<26
      · by_cases h25 : j<25
        · exact chunk_at 24 1 step_24 j (by omega) (by omega)
        · exact chunk_at 25 1 step_25 j (by omega) (by omega)
      · by_cases h27 : j<27
        · exact chunk_at 26 1 step_26 j (by omega) (by omega)
        · exact chunk_at 27 1 step_27 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_14
