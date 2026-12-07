module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_0 : verifyChunk 0 1=true := by decide +kernel
private theorem step_1 : verifyChunk 1 1=true := by decide +kernel
private theorem step_2 : verifyChunk 2 1=true := by decide +kernel
private theorem step_3 : verifyChunk 3 1=true := by decide +kernel
private theorem step_4 : verifyChunk 4 1=true := by decide +kernel
private theorem step_5 : verifyChunk 5 1=true := by decide +kernel
private theorem step_6 : verifyChunk 6 1=true := by decide +kernel
private theorem step_7 : verifyChunk 7 1=true := by decide +kernel
private theorem step_8 : verifyChunk 8 1=true := by decide +kernel
private theorem step_9 : verifyChunk 9 1=true := by decide +kernel
private theorem step_10 : verifyChunk 10 1=true := by decide +kernel
private theorem step_11 : verifyChunk 11 1=true := by decide +kernel
private theorem step_12 : verifyChunk 12 1=true := by decide +kernel
private theorem step_13 : verifyChunk 13 1=true := by decide +kernel

theorem rows_0 (j : Nat) (lo : 0≤j) (hi : j<14) : rowScore j=(expected j:Int) := by
  by_cases h7 : j<7
  · by_cases h3 : j<3
    · by_cases h1 : j<1
      · exact chunk_at 0 1 step_0 j (by omega) (by omega)
      · by_cases h2 : j<2
        · exact chunk_at 1 1 step_1 j (by omega) (by omega)
        · exact chunk_at 2 1 step_2 j (by omega) (by omega)
    · by_cases h5 : j<5
      · by_cases h4 : j<4
        · exact chunk_at 3 1 step_3 j (by omega) (by omega)
        · exact chunk_at 4 1 step_4 j (by omega) (by omega)
      · by_cases h6 : j<6
        · exact chunk_at 5 1 step_5 j (by omega) (by omega)
        · exact chunk_at 6 1 step_6 j (by omega) (by omega)
  · by_cases h10 : j<10
    · by_cases h8 : j<8
      · exact chunk_at 7 1 step_7 j (by omega) (by omega)
      · by_cases h9 : j<9
        · exact chunk_at 8 1 step_8 j (by omega) (by omega)
        · exact chunk_at 9 1 step_9 j (by omega) (by omega)
    · by_cases h12 : j<12
      · by_cases h11 : j<11
        · exact chunk_at 10 1 step_10 j (by omega) (by omega)
        · exact chunk_at 11 1 step_11 j (by omega) (by omega)
      · by_cases h13 : j<13
        · exact chunk_at 12 1 step_12 j (by omega) (by omega)
        · exact chunk_at 13 1 step_13 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_0
