import ProgressionCertificate

namespace WindowCertificate.Case26

private def rows : List (Fin 26) := [19, 20, 21, 22, 23, 25]
private def slots : List Nat := [16, 19, 20, 40, 42]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 26 2295680 60 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 20 2295680 60 114784 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 21 2295680 60 109318 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 22 2295680 60 104349 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 23 2295680 60 99812 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 24 2295680 60 95653 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 26 2295680 60 88295 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 26 2295680 L') : 61 ≤ L' := by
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

end WindowCertificate.Case26
