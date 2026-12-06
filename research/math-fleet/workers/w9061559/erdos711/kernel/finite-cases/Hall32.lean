import ProgressionCertificate

namespace WindowCertificate.Case32

private def rows : List (Fin 32) := [25, 27, 28, 29, 30, 31]
private def slots : List Nat := [24, 26, 52, 55, 56]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 32 1888744 78 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 26 1888744 78 72644 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 28 1888744 78 67455 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 29 1888744 78 65129 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 30 1888744 78 62958 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 31 1888744 78 60927 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 32 1888744 78 59023 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 32 1888744 L') : 79 ≤ L' := by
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

end WindowCertificate.Case32
