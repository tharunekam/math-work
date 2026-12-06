import ProgressionCertificate

namespace WindowCertificate.Case100

private def rows : List (Fin 100) := [93, 95, 96, 97, 98, 99]
private def slots : List Nat := [92, 94, 188, 191, 192]

/-- These 6 distinct moduli have only 5 eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple 100 15418893508 282 := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverProgression 94 15418893508 282 164030782 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 96 15418893508 282 160613474 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 97 15418893508 282 158957665 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 98 15418893508 282 157335648 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 99 15418893508 282 155746399 2 slots (by decide) (by decide) (by decide)
  · exact coverProgression 100 15418893508 282 154188935 2 slots (by decide) (by decide) (by decide)

theorem minimum_length_bound (L' : Nat) (h : HasTuple 100 15418893508 L') : 283 ≤ L' := by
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

end WindowCertificate.Case100
