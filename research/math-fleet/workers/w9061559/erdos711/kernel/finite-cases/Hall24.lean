import ProgressionCertificate

namespace WindowCertificate.Case24

private def rows : List (Fin 24) := [16, 18, 19, 20, 22, 23]
private def slots : List Nat := [14, 15, 17, 34, 38]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 24 3326866 51 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 17 3326866 51 195698 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 19 3326866 51 175098 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 20 3326866 51 166343 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 21 3326866 51 158422 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 23 3326866 51 144646 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 24 3326866 51 138619 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 24 3326866 L') : 52 ≤ L' := by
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

end WindowCertificate.Case24
