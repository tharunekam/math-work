import ProgressionCertificate

namespace WindowCertificate.Case31

private def rows : List (Fin 31) := [24, 25, 26, 27, 28, 30]
private def slots : List Nat := [21, 24, 25, 50, 52]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 31 151912100 75 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 25 151912100 75 6076484 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 26 151912100 75 5842773 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 27 151912100 75 5626374 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 28 151912100 75 5425432 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 29 151912100 75 5238348 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 31 151912100 75 4900390 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 31 151912100 L') : 76 ≤ L' := by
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

end WindowCertificate.Case31
