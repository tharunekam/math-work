import BinaryOddDivisorClasses

namespace BinaryCofactorDensity

/-- Every positive-step arithmetic progression contains arbitrarily late blocks
of any prescribed length that avoid a set of natural density zero. -/
theorem density_zero_progression_gaps (marked : Nat → Bool)
    (density : ∀ k : Nat, ∃ T : Nat, ∀ X ≥ T,
      k * ((List.range X).filter marked).length ≤ X)
    (a s length B : Nat) (hs : 0 < s) :
    ∃ j : Nat, B < j ∧ ∀ i < length, marked (a + s * (j + i)) = false := by
  classical
  by_cases empty : length = 0
  · exact ⟨B + 1, by omega, by intro i hi; omega⟩
  apply Classical.byContradiction
  intro noGap
  let start := B + 1
  let base := a + s * start
  let width := s * length
  have width_pos : 0 < width := Nat.mul_pos hs (by omega)
  have hit (m : Nat) : ∃ i < length,
      marked (base + width * m + s * i) = true := by
    have h : ¬ ∀ i < length, marked (a + s * (start + length * m + i)) = false := by
      intro gap
      exact noGap ⟨start + length * m, by dsimp [start]; omega, gap⟩
    obtain ⟨i, fails⟩ := Classical.not_forall.mp h
    obtain ⟨hi, marked_i⟩ := Classical.not_imp.mp fails
    refine ⟨i, hi, ?_⟩
    simpa only [base, width, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using
      Bool.of_not_eq_false marked_i
  have abundance (m : Nat) : m ≤ ((List.range (base + width * m)).filter marked).length := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      obtain ⟨i, hi, hmarked⟩ := hit m
      let chunk := (List.range width).map ((base + width * m) + ·)
      have hmem : base + width * m + s * i ∈ chunk.filter marked := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_map.mpr ⟨s*i, List.mem_range.mpr (Nat.mul_lt_mul_of_pos_left hi hs), rfl⟩,
          hmarked⟩
      have hpos : 0 < (chunk.filter marked).length := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
      rw [Nat.mul_succ, ← Nat.add_assoc, List.range_add, List.filter_append, List.length_append]
      change m + 1 ≤ ((List.range (base + width * m)).filter marked).length + (chunk.filter marked).length
      omega
  obtain ⟨T, eventual⟩ := density (width + 1)
  let m := base + T + 1
  have le_width : m ≤ width * m := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right m width_pos
  have large : T ≤ base + width * m := by dsimp [m] at le_width ⊢; omega
  have upper := Nat.le_trans (Nat.mul_le_mul_left (width + 1) (abundance m)) (eventual _ large)
  rw [Nat.add_mul, Nat.one_mul] at upper
  have : base < m := by dsimp [m]; omega
  omega

/-- Every positive-step progression has arbitrarily late consecutive blocks
in which every term fails the divisor-class condition. -/
theorem divisor_class_progression_gaps (a s length B : Nat) (hs : 0 < s) :
    ∃ j : Nat, B < j ∧ ∀ i < length, ¬ allowedDivisors (a + s * (j + i)) := by
  obtain ⟨j, hj, gap⟩ :=
    density_zero_progression_gaps divisorMark divisor_class_density_zero a s length B hs
  refine ⟨j, hj, fun i hi allowed => ?_⟩
  have accepted := (divisorMark_iff _).mpr allowed
  simp [gap i hi] at accepted

#print axioms density_zero_progression_gaps
#print axioms divisor_class_progression_gaps

end BinaryCofactorDensity
