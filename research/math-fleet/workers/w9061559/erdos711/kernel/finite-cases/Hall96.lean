import ProgressionCertificate

namespace WindowCertificate.Case96

private def rows : List (Fin 96) := [70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 84, 85, 86, 88, 90, 91, 92, 93, 95]
private def slots : List Nat := [45, 49, 51, 55, 65, 69, 71, 131, 132, 134, 139, 141, 142, 144, 213, 217, 219, 233, 237]

/-- These 20 distinct moduli have only 19 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 96 3877657243215608104459610275731 284 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 71 3877657243215608104459610275731 284 54614890749515607105064933461 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 72 3877657243215608104459610275731 284 53856350600216779228605698274 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 73 3877657243215608104459610275731 284 53118592372816549376159044873 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 74 3877657243215608104459610275731 284 52400773556967677087292030753 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 75 3877657243215608104459610275731 284 51702096576208108059461470343 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 76 3877657243215608104459610275731 284 51021805831784317163942240470 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 77 3877657243215608104459610275731 284 50359184976826079278696237347 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 79 3877657243215608104459610275731 284 49084268901463393727336838933 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 81 3877657243215608104459610275731 284 47872311644637137092093954021 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 82 3877657243215608104459610275731 284 47288502966044001273897686289 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 83 3877657243215608104459610275731 284 46718761966453109692284461153 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 85 3877657243215608104459610275731 284 45619496979007154170113062067 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 86 3877657243215608104459610275731 284 45089037711809396563483840415 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 87 3877657243215608104459610275731 284 44570772910524231085742646847 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 89 3877657243215608104459610275731 284 43569182508040540499546182873 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 91 3877657243215608104459610275731 284 42611618057314374774281431601 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 92 3877657243215608104459610275731 284 42148448295821827222387068214 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 93 3877657243215608104459610275731 284 41695239174361377467307637373 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 94 3877657243215608104459610275731 284 41251672800166043664463939103 3 slots (by decide) (by decide) (by decide)
  · exact coverProgression 96 3877657243215608104459610275731 284 40392262950162584421454273705 3 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 96 3877657243215608104459610275731 L') : 285 ≤ L' := by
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

end WindowCertificate.Case96
