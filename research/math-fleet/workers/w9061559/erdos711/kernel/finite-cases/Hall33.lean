import ProgressionCertificate

namespace WindowCertificate.Case33

private def rows : List (Fin 33) := [26, 27, 28, 29, 30, 31, 32]
private def slots : List Nat := [21, 24, 27, 52, 54, 56]

/-- These 7 distinct moduli have only 6 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 33 235636776 80 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 27 235636776 80 8727288 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 28 235636776 80 8415599 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 29 235636776 80 8125406 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 30 235636776 80 7854559 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 31 235636776 80 7601186 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 32 235636776 80 7363649 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 33 235636776 80 7140508 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 33 235636776 L') : 81 ≤ L' := by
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

end WindowCertificate.Case33
