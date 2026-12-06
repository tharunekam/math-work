import ProgressionCertificate

namespace WindowCertificate.Case35

private def rows : List (Fin 35) := [28, 30, 31, 32, 33, 34]
private def slots : List Nat := [27, 29, 58, 61, 62]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 35 12800803 87 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 29 12800803 87 441407 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 31 12800803 87 412929 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 32 12800803 87 400025 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 33 12800803 87 387903 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 34 12800803 87 376494 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 35 12800803 87 365737 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 35 12800803 L') : 88 ≤ L' := by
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

end WindowCertificate.Case35
