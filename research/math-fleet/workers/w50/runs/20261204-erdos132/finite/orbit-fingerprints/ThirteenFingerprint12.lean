import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint12
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value300 : fingerprint (representative 300)=1703784 := by
  rw [lookup300] <;> decide

private theorem value301 : fingerprint (representative 301)=1243464 := by
  rw [lookup301] <;> decide

private theorem value302 : fingerprint (representative 302)=1724232 := by
  rw [lookup302] <;> decide

private theorem value303 : fingerprint (representative 303)=1022304 := by
  rw [lookup303] <;> decide

private theorem value304 : fingerprint (representative 304)=1021248 := by
  rw [lookup304] <;> decide

private theorem value305 : fingerprint (representative 305)=1059264 := by
  rw [lookup305] <;> decide

private theorem value306 : fingerprint (representative 306)=1275960 := by
  rw [lookup306] <;> decide

private theorem value307 : fingerprint (representative 307)=1229352 := by
  rw [lookup307] <;> decide

private theorem value308 : fingerprint (representative 308)=1804056 := by
  rw [lookup308] <;> decide

private theorem value309 : fingerprint (representative 309)=1453272 := by
  rw [lookup309] <;> decide

private theorem value310 : fingerprint (representative 310)=1480152 := by
  rw [lookup310] <;> decide

private theorem value311 : fingerprint (representative 311)=1638096 := by
  rw [lookup311] <;> decide

private theorem value312 : fingerprint (representative 312)=1427592 := by
  rw [lookup312] <;> decide

private theorem value313 : fingerprint (representative 313)=1759416 := by
  rw [lookup313] <;> decide

private theorem value314 : fingerprint (representative 314)=1497144 := by
  rw [lookup314] <;> decide

private theorem value315 : fingerprint (representative 315)=2275464 := by
  rw [lookup315] <;> decide

private theorem value316 : fingerprint (representative 316)=1971768 := by
  rw [lookup316] <;> decide

private theorem value317 : fingerprint (representative 317)=2217744 := by
  rw [lookup317] <;> decide

private theorem value318 : fingerprint (representative 318)=1409472 := by
  rw [lookup318] <;> decide

private theorem value319 : fingerprint (representative 319)=1138008 := by
  rw [lookup319] <;> decide

private theorem value320 : fingerprint (representative 320)=939912 := by
  rw [lookup320] <;> decide

private theorem value321 : fingerprint (representative 321)=1306968 := by
  rw [lookup321] <;> decide

private theorem value322 : fingerprint (representative 322)=1065816 := by
  rw [lookup322] <;> decide

private theorem value323 : fingerprint (representative 323)=899856 := by
  rw [lookup323] <;> decide

private theorem value324 : fingerprint (representative 324)=1737888 := by
  rw [lookup324] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (300,1703784),
  (301,1243464),
  (302,1724232),
  (303,1022304),
  (304,1021248),
  (305,1059264),
  (306,1275960),
  (307,1229352),
  (308,1804056),
  (309,1453272),
  (310,1480152),
  (311,1638096),
  (312,1427592),
  (313,1759416),
  (314,1497144),
  (315,2275464),
  (316,1971768),
  (317,2217744),
  (318,1409472),
  (319,1138008),
  (320,939912),
  (321,1306968),
  (322,1065816),
  (323,899856),
  (324,1737888)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value300
  · exact value301
  · exact value302
  · exact value303
  · exact value304
  · exact value305
  · exact value306
  · exact value307
  · exact value308
  · exact value309
  · exact value310
  · exact value311
  · exact value312
  · exact value313
  · exact value314
  · exact value315
  · exact value316
  · exact value317
  · exact value318
  · exact value319
  · exact value320
  · exact value321
  · exact value322
  · exact value323
  · exact value324

end Erdos132.ThirteenFingerprint.ThirteenFingerprint12
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint12.certified
