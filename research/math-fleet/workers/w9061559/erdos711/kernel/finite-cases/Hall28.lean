import ProgressionCertificate

namespace WindowCertificate.Case28

private def rows : List (Fin 28) := [21, 23, 24, 25, 26, 27]
private def slots : List Nat := [20, 22, 44, 47, 48]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 28 421828 66 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 22 421828 66 19174 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 24 421828 66 17576 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 25 421828 66 16873 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 26 421828 66 16224 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 27 421828 66 15623 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 28 421828 66 15065 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 28 421828 L') : 67 ≤ L' := by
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

end WindowCertificate.Case28
