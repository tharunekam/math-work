import ProgressionCertificate

namespace WindowCertificate.Case29

private def rows : List (Fin 29) := [22, 24, 25, 26, 27, 28]
private def slots : List Nat := [21, 23, 46, 49, 50]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 29 47420779 69 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 23 47420779 69 2061773 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 25 47420779 69 1896831 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 26 47420779 69 1823876 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 27 47420779 69 1756325 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 28 47420779 69 1693599 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 29 47420779 69 1635199 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 29 47420779 L') : 70 ≤ L' := by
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

end WindowCertificate.Case29
