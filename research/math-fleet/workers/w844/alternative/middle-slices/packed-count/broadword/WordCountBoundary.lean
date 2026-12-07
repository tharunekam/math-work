module
public import WordCountChunked

@[expose] public section
namespace W844.PackedWordLanes

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private noncomputable def boundaryCertificate : PLift (
    packedCount 0 0 = 0 ∧
    packedCount (2^65520 - 1) 65520 = 65520 ∧
    packedCount (2^65535 - 1) 65535 = 65535 ∧
    packedCount (2^65536 - 1) 65536 = 65536 ∧
    packedCount (2^524286 - 1) 524286 = 524286 ∧
    packedCount (2^524286) 524286 = 0 ∧
    packedCount ((2^65536 - 1) / 3) 65536 = 32768) := ⟨by decide +kernel⟩

theorem boundary_checks :
    packedCount 0 0 = 0 ∧
    packedCount (2^65520 - 1) 65520 = 65520 ∧
    packedCount (2^65535 - 1) 65535 = 65535 ∧
    packedCount (2^65536 - 1) 65536 = 65536 ∧
    packedCount (2^524286 - 1) 524286 = 524286 ∧
    packedCount (2^524286) 524286 = 0 ∧
    packedCount ((2^65536 - 1) / 3) 65536 = 32768 := boundaryCertificate.down

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.boundary_checks
