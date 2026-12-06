import ProgressionCertificate

namespace WindowCertificate.Case23

private def rows : List (Fin 23) := [16, 18, 19, 20, 21, 22]
private def slots : List Nat := [15, 17, 34, 37, 38]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 23 5354983 51 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 17 5354983 51 314999 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 19 5354983 51 281841 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 20 5354983 51 267749 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 21 5354983 51 254999 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 22 5354983 51 243408 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 23 5354983 51 232825 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 23 5354983 L') : 52 ≤ L' := by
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

end WindowCertificate.Case23
