import ThirteenDegreeMoments
import ThirteenOrbitRepresentatives

namespace Erdos132.ThirteenFingerprint.ThirteenFingerprint05
open Erdos132.ThirteenWordOrbit
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private theorem value125 : fingerprint (representative 125)=1150200 := by
  rw [lookup125] <;> decide

private theorem value126 : fingerprint (representative 126)=1606056 := by
  rw [lookup126] <;> decide

private theorem value127 : fingerprint (representative 127)=1694832 := by
  rw [lookup127] <;> decide

private theorem value128 : fingerprint (representative 128)=1566816 := by
  rw [lookup128] <;> decide

private theorem value129 : fingerprint (representative 129)=2294400 := by
  rw [lookup129] <;> decide

private theorem value130 : fingerprint (representative 130)=1794000 := by
  rw [lookup130] <;> decide

private theorem value131 : fingerprint (representative 131)=1749720 := by
  rw [lookup131] <;> decide

private theorem value132 : fingerprint (representative 132)=1705680 := by
  rw [lookup132] <;> decide

private theorem value133 : fingerprint (representative 133)=2646312 := by
  rw [lookup133] <;> decide

private theorem value134 : fingerprint (representative 134)=2318280 := by
  rw [lookup134] <;> decide

private theorem value135 : fingerprint (representative 135)=2613912 := by
  rw [lookup135] <;> decide

private theorem value136 : fingerprint (representative 136)=2821128 := by
  rw [lookup136] <;> decide

private theorem value137 : fingerprint (representative 137)=2021352 := by
  rw [lookup137] <;> decide

private theorem value138 : fingerprint (representative 138)=2364960 := by
  rw [lookup138] <;> decide

private theorem value139 : fingerprint (representative 139)=2020848 := by
  rw [lookup139] <;> decide

private theorem value140 : fingerprint (representative 140)=1846704 := by
  rw [lookup140] <;> decide

private theorem value141 : fingerprint (representative 141)=2748096 := by
  rw [lookup141] <;> decide

private theorem value142 : fingerprint (representative 142)=2445144 := by
  rw [lookup142] <;> decide

private theorem value143 : fingerprint (representative 143)=2180496 := by
  rw [lookup143] <;> decide

private theorem value144 : fingerprint (representative 144)=3182904 := by
  rw [lookup144] <;> decide

private theorem value145 : fingerprint (representative 145)=2688792 := by
  rw [lookup145] <;> decide

private theorem value146 : fingerprint (representative 146)=2777616 := by
  rw [lookup146] <;> decide

private theorem value147 : fingerprint (representative 147)=3010872 := by
  rw [lookup147] <;> decide

private theorem value148 : fingerprint (representative 148)=2250288 := by
  rw [lookup148] <;> decide

private theorem value149 : fingerprint (representative 149)=2890128 := by
  rw [lookup149] <;> decide

def rows : List (Fin 325 × ℕ) := [
  (125,1150200),
  (126,1606056),
  (127,1694832),
  (128,1566816),
  (129,2294400),
  (130,1794000),
  (131,1749720),
  (132,1705680),
  (133,2646312),
  (134,2318280),
  (135,2613912),
  (136,2821128),
  (137,2021352),
  (138,2364960),
  (139,2020848),
  (140,1846704),
  (141,2748096),
  (142,2445144),
  (143,2180496),
  (144,3182904),
  (145,2688792),
  (146,2777616),
  (147,3010872),
  (148,2250288),
  (149,2890128)]

theorem certified {r : Fin 325 × ℕ} (mem : r ∈ rows) : fingerprint (representative r.1)=r.2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact value125
  · exact value126
  · exact value127
  · exact value128
  · exact value129
  · exact value130
  · exact value131
  · exact value132
  · exact value133
  · exact value134
  · exact value135
  · exact value136
  · exact value137
  · exact value138
  · exact value139
  · exact value140
  · exact value141
  · exact value142
  · exact value143
  · exact value144
  · exact value145
  · exact value146
  · exact value147
  · exact value148
  · exact value149

end Erdos132.ThirteenFingerprint.ThirteenFingerprint05
#print axioms Erdos132.ThirteenFingerprint.ThirteenFingerprint05.certified
