import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint01
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value25 : fingerprint (representative 25)=2209536 := by
  rw [lookup25] <;> decide

private theorem value26 : fingerprint (representative 26)=1499376 := by
  rw [lookup26] <;> decide

private theorem value27 : fingerprint (representative 27)=2110368 := by
  rw [lookup27] <;> decide

private theorem value28 : fingerprint (representative 28)=2102040 := by
  rw [lookup28] <;> decide

private theorem value29 : fingerprint (representative 29)=2034168 := by
  rw [lookup29] <;> decide

private theorem value30 : fingerprint (representative 30)=2351928 := by
  rw [lookup30] <;> decide

private theorem value31 : fingerprint (representative 31)=1395024 := by
  rw [lookup31] <;> decide

private theorem value32 : fingerprint (representative 32)=1361544 := by
  rw [lookup32] <;> decide

private theorem value33 : fingerprint (representative 33)=1862112 := by
  rw [lookup33] <;> decide

private theorem value34 : fingerprint (representative 34)=1878384 := by
  rw [lookup34] <;> decide

private theorem value35 : fingerprint (representative 35)=1977648 := by
  rw [lookup35] <;> decide

private theorem value36 : fingerprint (representative 36)=1684176 := by
  rw [lookup36] <;> decide

private theorem value37 : fingerprint (representative 37)=2214624 := by
  rw [lookup37] <;> decide

private theorem value38 : fingerprint (representative 38)=1920072 := by
  rw [lookup38] <;> decide

private theorem value39 : fingerprint (representative 39)=2227872 := by
  rw [lookup39] <;> decide

private theorem value40 : fingerprint (representative 40)=2046696 := by
  rw [lookup40] <;> decide

private theorem value41 : fingerprint (representative 41)=1458768 := by
  rw [lookup41] <;> decide

private theorem value42 : fingerprint (representative 42)=1452864 := by
  rw [lookup42] <;> decide

private theorem value43 : fingerprint (representative 43)=1850904 := by
  rw [lookup43] <;> decide

private theorem value44 : fingerprint (representative 44)=2131920 := by
  rw [lookup44] <;> decide

private theorem value45 : fingerprint (representative 45)=1292256 := by
  rw [lookup45] <;> decide

private theorem value46 : fingerprint (representative 46)=1296936 := by
  rw [lookup46] <;> decide

private theorem value47 : fingerprint (representative 47)=3167832 := by
  rw [lookup47] <;> decide

private theorem value48 : fingerprint (representative 48)=2388888 := by
  rw [lookup48] <;> decide

private theorem value49 : fingerprint (representative 49)=3667632 := by
  rw [lookup49] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (25,2209536),
  (26,1499376),
  (27,2110368),
  (28,2102040),
  (29,2034168),
  (30,2351928),
  (31,1395024),
  (32,1361544),
  (33,1862112),
  (34,1878384),
  (35,1977648),
  (36,1684176),
  (37,2214624),
  (38,1920072),
  (39,2227872),
  (40,2046696),
  (41,1458768),
  (42,1452864),
  (43,1850904),
  (44,2131920),
  (45,1292256),
  (46,1296936),
  (47,3167832),
  (48,2388888),
  (49,3667632)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value25
  · exact value26
  · exact value27
  · exact value28
  · exact value29
  · exact value30
  · exact value31
  · exact value32
  · exact value33
  · exact value34
  · exact value35
  · exact value36
  · exact value37
  · exact value38
  · exact value39
  · exact value40
  · exact value41
  · exact value42
  · exact value43
  · exact value44
  · exact value45
  · exact value46
  · exact value47
  · exact value48
  · exact value49

end Erdos132.ThirteenFingerprint.ThirteenFingerprint01
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint01.certified
