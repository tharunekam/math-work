import ProgressionCertificate

namespace WindowCertificate.Case27

private def rows : List (Fin 27) := [20, 21, 22, 23, 24, 25, 26]
private def slots : List Nat := [18, 20, 21, 42, 44, 45]

/-- These 7 distinct moduli have only 6 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 27 119637630 63 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 21 119637630 63 5697030 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 22 119637630 63 5438074 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 23 119637630 63 5201636 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 24 119637630 63 4984901 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 25 119637630 63 4785505 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 26 119637630 63 4601447 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 27 119637630 63 4431023 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 27 119637630 L') : 64 ≤ L' := by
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

end WindowCertificate.Case27
