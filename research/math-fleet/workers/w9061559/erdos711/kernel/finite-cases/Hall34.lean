import ProgressionCertificate

namespace WindowCertificate.Case34

private def rows : List (Fin 34) := [27, 29, 30, 31, 32, 33]
private def slots : List Nat := [24, 25, 28, 56, 58]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 34 14075432 84 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 28 14075432 84 502694 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 30 14075432 84 469181 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 31 14075432 84 454046 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 32 14075432 84 439857 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 33 14075432 84 426528 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 34 14075432 84 413983 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 34 14075432 L') : 85 ≤ L' := by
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

end WindowCertificate.Case34
