import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint02
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value50 : fingerprint (representative 50)=2638680 := by
  rw [lookup50] <;> decide

private theorem value51 : fingerprint (representative 51)=2708160 := by
  rw [lookup51] <;> decide

private theorem value52 : fingerprint (representative 52)=2486616 := by
  rw [lookup52] <;> decide

private theorem value53 : fingerprint (representative 53)=3079704 := by
  rw [lookup53] <;> decide

private theorem value54 : fingerprint (representative 54)=1930608 := by
  rw [lookup54] <;> decide

private theorem value55 : fingerprint (representative 55)=3111936 := by
  rw [lookup55] <;> decide

private theorem value56 : fingerprint (representative 56)=2127600 := by
  rw [lookup56] <;> decide

private theorem value57 : fingerprint (representative 57)=2727456 := by
  rw [lookup57] <;> decide

private theorem value58 : fingerprint (representative 58)=3071400 := by
  rw [lookup58] <;> decide

private theorem value59 : fingerprint (representative 59)=3134952 := by
  rw [lookup59] <;> decide

private theorem value60 : fingerprint (representative 60)=2830560 := by
  rw [lookup60] <;> decide

private theorem value61 : fingerprint (representative 61)=2425944 := by
  rw [lookup61] <;> decide

private theorem value62 : fingerprint (representative 62)=2559120 := by
  rw [lookup62] <;> decide

private theorem value63 : fingerprint (representative 63)=3233616 := by
  rw [lookup63] <;> decide

private theorem value64 : fingerprint (representative 64)=2333184 := by
  rw [lookup64] <;> decide

private theorem value65 : fingerprint (representative 65)=2642640 := by
  rw [lookup65] <;> decide

private theorem value66 : fingerprint (representative 66)=2754840 := by
  rw [lookup66] <;> decide

private theorem value67 : fingerprint (representative 67)=2146104 := by
  rw [lookup67] <;> decide

private theorem value68 : fingerprint (representative 68)=2731728 := by
  rw [lookup68] <;> decide

private theorem value69 : fingerprint (representative 69)=2840184 := by
  rw [lookup69] <;> decide

private theorem value70 : fingerprint (representative 70)=2464416 := by
  rw [lookup70] <;> decide

private theorem value71 : fingerprint (representative 71)=3026784 := by
  rw [lookup71] <;> decide

private theorem value72 : fingerprint (representative 72)=3099840 := by
  rw [lookup72] <;> decide

private theorem value73 : fingerprint (representative 73)=2796096 := by
  rw [lookup73] <;> decide

private theorem value74 : fingerprint (representative 74)=2896776 := by
  rw [lookup74] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (50,2638680),
  (51,2708160),
  (52,2486616),
  (53,3079704),
  (54,1930608),
  (55,3111936),
  (56,2127600),
  (57,2727456),
  (58,3071400),
  (59,3134952),
  (60,2830560),
  (61,2425944),
  (62,2559120),
  (63,3233616),
  (64,2333184),
  (65,2642640),
  (66,2754840),
  (67,2146104),
  (68,2731728),
  (69,2840184),
  (70,2464416),
  (71,3026784),
  (72,3099840),
  (73,2796096),
  (74,2896776)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value50
  · exact value51
  · exact value52
  · exact value53
  · exact value54
  · exact value55
  · exact value56
  · exact value57
  · exact value58
  · exact value59
  · exact value60
  · exact value61
  · exact value62
  · exact value63
  · exact value64
  · exact value65
  · exact value66
  · exact value67
  · exact value68
  · exact value69
  · exact value70
  · exact value71
  · exact value72
  · exact value73
  · exact value74

end Erdos132.ThirteenFingerprint.ThirteenFingerprint02
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint02.certified
