import ProgressionCertificate

namespace WindowCertificate.Case25

private def rows : List (Fin 25) := [18, 20, 21, 22, 23, 24]
private def slots : List Nat := [17, 19, 38, 41, 42]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 25 14834383 57 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 19 14834383 57 780757 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 21 14834383 57 706399 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 22 14834383 57 674290 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 23 14834383 57 644973 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 24 14834383 57 618099 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 25 14834383 57 593375 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 25 14834383 L') : 58 ≤ L' := by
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

end WindowCertificate.Case25
