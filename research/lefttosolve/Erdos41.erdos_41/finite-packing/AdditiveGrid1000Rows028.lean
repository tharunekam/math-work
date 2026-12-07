module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_28 : verifyChunk 28 1=true := by decide +kernel
private theorem step_29 : verifyChunk 29 1=true := by decide +kernel
private theorem step_30 : verifyChunk 30 1=true := by decide +kernel
private theorem step_31 : verifyChunk 31 1=true := by decide +kernel
private theorem step_32 : verifyChunk 32 1=true := by decide +kernel
private theorem step_33 : verifyChunk 33 1=true := by decide +kernel
private theorem step_34 : verifyChunk 34 1=true := by decide +kernel
private theorem step_35 : verifyChunk 35 1=true := by decide +kernel
private theorem step_36 : verifyChunk 36 1=true := by decide +kernel
private theorem step_37 : verifyChunk 37 1=true := by decide +kernel
private theorem step_38 : verifyChunk 38 1=true := by decide +kernel
private theorem step_39 : verifyChunk 39 1=true := by decide +kernel
private theorem step_40 : verifyChunk 40 1=true := by decide +kernel
private theorem step_41 : verifyChunk 41 1=true := by decide +kernel

theorem rows_28 (j : Nat) (lo : 28≤j) (hi : j<42) : rowScore j=(expected j:Int) := by
  by_cases h35 : j<35
  · by_cases h31 : j<31
    · by_cases h29 : j<29
      · exact chunk_at 28 1 step_28 j (by omega) (by omega)
      · by_cases h30 : j<30
        · exact chunk_at 29 1 step_29 j (by omega) (by omega)
        · exact chunk_at 30 1 step_30 j (by omega) (by omega)
    · by_cases h33 : j<33
      · by_cases h32 : j<32
        · exact chunk_at 31 1 step_31 j (by omega) (by omega)
        · exact chunk_at 32 1 step_32 j (by omega) (by omega)
      · by_cases h34 : j<34
        · exact chunk_at 33 1 step_33 j (by omega) (by omega)
        · exact chunk_at 34 1 step_34 j (by omega) (by omega)
  · by_cases h38 : j<38
    · by_cases h36 : j<36
      · exact chunk_at 35 1 step_35 j (by omega) (by omega)
      · by_cases h37 : j<37
        · exact chunk_at 36 1 step_36 j (by omega) (by omega)
        · exact chunk_at 37 1 step_37 j (by omega) (by omega)
    · by_cases h40 : j<40
      · by_cases h39 : j<39
        · exact chunk_at 38 1 step_38 j (by omega) (by omega)
        · exact chunk_at 39 1 step_39 j (by omega) (by omega)
      · by_cases h41 : j<41
        · exact chunk_at 40 1 step_40 j (by omega) (by omega)
        · exact chunk_at 41 1 step_41 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_28
