import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint00
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value0 : fingerprint (representative 0)=3139776 := by
  rw [lookup0] <;> decide

private theorem value1 : fingerprint (representative 1)=2249904 := by
  rw [lookup1] <;> decide

private theorem value2 : fingerprint (representative 2)=2413560 := by
  rw [lookup2] <;> decide

private theorem value3 : fingerprint (representative 3)=2896320 := by
  rw [lookup3] <;> decide

private theorem value4 : fingerprint (representative 4)=2378472 := by
  rw [lookup4] <;> decide

private theorem value5 : fingerprint (representative 5)=2070480 := by
  rw [lookup5] <;> decide

private theorem value6 : fingerprint (representative 6)=3266088 := by
  rw [lookup6] <;> decide

private theorem value7 : fingerprint (representative 7)=3197160 := by
  rw [lookup7] <;> decide

private theorem value8 : fingerprint (representative 8)=1814400 := by
  rw [lookup8] <;> decide

private theorem value9 : fingerprint (representative 9)=2109912 := by
  rw [lookup9] <;> decide

private theorem value10 : fingerprint (representative 10)=2072616 := by
  rw [lookup10] <;> decide

private theorem value11 : fingerprint (representative 11)=1626672 := by
  rw [lookup11] <;> decide

private theorem value12 : fingerprint (representative 12)=2527392 := by
  rw [lookup12] <;> decide

private theorem value13 : fingerprint (representative 13)=2001960 := by
  rw [lookup13] <;> decide

private theorem value14 : fingerprint (representative 14)=1684824 := by
  rw [lookup14] <;> decide

private theorem value15 : fingerprint (representative 15)=2064648 := by
  rw [lookup15] <;> decide

private theorem value16 : fingerprint (representative 16)=2180136 := by
  rw [lookup16] <;> decide

private theorem value17 : fingerprint (representative 17)=1502088 := by
  rw [lookup17] <;> decide

private theorem value18 : fingerprint (representative 18)=2456544 := by
  rw [lookup18] <;> decide

private theorem value19 : fingerprint (representative 19)=2102808 := by
  rw [lookup19] <;> decide

private theorem value20 : fingerprint (representative 20)=2393976 := by
  rw [lookup20] <;> decide

private theorem value21 : fingerprint (representative 21)=2207208 := by
  rw [lookup21] <;> decide

private theorem value22 : fingerprint (representative 22)=1579128 := by
  rw [lookup22] <;> decide

private theorem value23 : fingerprint (representative 23)=1539000 := by
  rw [lookup23] <;> decide

private theorem value24 : fingerprint (representative 24)=1793928 := by
  rw [lookup24] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (0,3139776),
  (1,2249904),
  (2,2413560),
  (3,2896320),
  (4,2378472),
  (5,2070480),
  (6,3266088),
  (7,3197160),
  (8,1814400),
  (9,2109912),
  (10,2072616),
  (11,1626672),
  (12,2527392),
  (13,2001960),
  (14,1684824),
  (15,2064648),
  (16,2180136),
  (17,1502088),
  (18,2456544),
  (19,2102808),
  (20,2393976),
  (21,2207208),
  (22,1579128),
  (23,1539000),
  (24,1793928)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value0
  · exact value1
  · exact value2
  · exact value3
  · exact value4
  · exact value5
  · exact value6
  · exact value7
  · exact value8
  · exact value9
  · exact value10
  · exact value11
  · exact value12
  · exact value13
  · exact value14
  · exact value15
  · exact value16
  · exact value17
  · exact value18
  · exact value19
  · exact value20
  · exact value21
  · exact value22
  · exact value23
  · exact value24

end Erdos132.ThirteenFingerprint.ThirteenFingerprint00
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint00.certified
