import ProgressionCertificate

namespace WindowCertificate.Case200

private def rows : List (Fin 200) := [168, 171, 172, 176, 177, 178, 179, 180, 181, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 196]
private def slots : List Nat := [137, 143, 145, 151, 155, 161, 169, 325, 329, 332, 334, 338, 341, 507, 513, 515, 521, 525, 531]

/-- These 20 distinct moduli have only 19 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 200 216553445528186691519036859325119159 676 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 169 216553445528186691519036859325119159 676 1281381334486311784136312777071711 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 172 216553445528186691519036859325119159 676 1259031660047597043715330577471623 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 173 216553445528186691519036859325119159 676 1251754020394142725543565660838839 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 177 216553445528186691519036859325119159 676 1223465793944557579203598075283159 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 178 216553445528186691519036859325119159 676 1216592390607790401792341906320894 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 179 216553445528186691519036859325119159 676 1209795785073668667704116532542565 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 180 216553445528186691519036859325119159 676 1203074697378814952883538107361773 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 181 216553445528186691519036859325119159 676 1196427875846335312259872150967509 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 182 216553445528186691519036859325119159 676 1189854096308718085269433292995160 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 183 216553445528186691519036859325119159 676 1183352161356211429065775187568957 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 184 216553445528186691519036859325119159 676 1176920899609710279994765539810430 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 186 216553445528186691519036859325119159 676 1164265836173046728596972361963006 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 187 216553445528186691519036859325119159 676 1158039815658752361064368231685129 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 188 216553445528186691519036859325119159 676 1151880029405248359143813081516591 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 189 216553445528186691519036859325119159 676 1145785426075061859889083911773117 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 190 216553445528186691519036859325119159 676 1139754976464140481679141364869048 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 191 216553445528186691519036859325119159 676 1133787672922443411094433818456121 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 192 216553445528186691519036859325119159 676 1127882528792639018328316975651662 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 193 216553445528186691519036859325119159 676 1122038577866252287663403416192327 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 197 216553445528186691519036859325119159 676 1099256068670998434106786087944767 3 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 200 216553445528186691519036859325119159 L') : 677 ≤ L' := by
  apply Nat.le_of_not_gt
  intro tooSmall
  obtain ⟨a, inj, ok⟩ := h
  apply no_tuple
  refine ⟨a, inj, ?_⟩
  intro i
  obtain ⟨lo, hi, dvd⟩ := ok i
  exact ⟨lo, by omega, dvd⟩

#print axioms no_tuple
#print axioms minimum_length_bound

end WindowCertificate.Case200
