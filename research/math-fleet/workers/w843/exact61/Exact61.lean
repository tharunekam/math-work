import Cases61
import Lower61

/-! The canonical covering function equals 131 throughout prime cutoffs 61 through 66. -/

namespace Fleet687.Exact61

private theorem small_primes_complete :
    ∀ p : Fin 62, p.val.Prime → p.val ∈ primes := by decide +kernel

theorem no_cover_132 : ¬ Green46.IsCoveredByResidues 61 132 := by
  rintro ⟨a, cover⟩
  apply no_cover_from_primes
  refine ⟨a, ?_⟩
  intro m lo hi
  obtain ⟨p, small, prime, hit⟩ := cover m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, small_primes_complete ⟨p, by omega⟩ prime, hit⟩

theorem cover_iff_length_le_131 (length : ℕ) :
    Green46.IsCoveredByResidues 61 length ↔ length ≤ 131 := by
  constructor
  · intro covered
    by_cases short : length ≤ 131
    · exact short
    · apply False.elim
      apply no_cover_132
      obtain ⟨a, whole⟩ := covered
      refine ⟨a, fun m hm => whole m ?_⟩
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
  · intro short
    obtain ⟨a, whole⟩ := cover_131
    refine ⟨a, fun m hm => whole m ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨lo, hi.trans short⟩

theorem Y_sixty_one : Erdos687.Y 61 = 131 := by
  rw [Erdos687.Y]
  exact IsGreatest.csSup_eq ⟨cover_131, fun n hn => (cover_iff_length_le_131 n).mp hn⟩

private theorem primes_through_66 : ∀ p : Fin 67, p.val.Prime → p.val ≤ 61 := by
  decide +kernel

/-- The complete covering function between the two consecutive prime cutoffs 61 and 67. -/
theorem Y_from_61_to_66 {x : ℕ} (lo : 61 ≤ x) (hi : x ≤ 66) : Erdos687.Y x = 131 := by
  have unchanged (n : ℕ) :
      Green46.IsCoveredByResidues x n ↔ Green46.IsCoveredByResidues 61 n := by
    constructor
    · rintro ⟨a, covered⟩
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨p, limit, prime, hit⟩ := covered m hm
      exact ⟨p, primes_through_66 ⟨p, by omega⟩ prime, prime, hit⟩
    · rintro ⟨a, covered⟩
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨p, limit, prime, hit⟩ := covered m hm
      exact ⟨p, limit.trans lo, prime, hit⟩
  rw [Erdos687.Y]
  exact IsGreatest.csSup_eq ⟨(unchanged 131).mpr cover_131, fun n hn =>
    (cover_iff_length_le_131 n).mp ((unchanged n).mp hn)⟩

#print axioms Y_from_61_to_66
#print axioms no_cover_132
#print axioms cover_iff_length_le_131
#print axioms Y_sixty_one

end Fleet687.Exact61
