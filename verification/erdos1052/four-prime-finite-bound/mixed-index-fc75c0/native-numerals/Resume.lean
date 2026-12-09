import ResidualNumeralWindow
namespace ResidualNumerals

/-- Every prime in the indicated residue class and size range occurs in the
137-row pure table or is the single exceptional index 2659. -/
theorem prime_coverage {r : Nat} (lo : 131 ≤ r) (hi : r ≤ 4096)
    (res : r % 8 = 3) (prime : ∀ d : Nat, d ∣ r → d = 1 ∨ d = r) :
    r ∈ singleIndices ∨ r = 2659 := by
  have hrange : r ∈ List.range 4097 := by
    apply List.mem_range.mpr
    omega
  have hsmall : (List.range 63).all (fun j => r % (j+2) != 0) = true := by
    apply List.all_eq_true.mpr
    intro j mem
    have hj := List.mem_range.mp mem
    have hn : r % (j+2) ≠ 0 := by
      intro he
      rcases prime _ (Nat.dvd_iff_mod_eq_zero.mpr he) with h | h <;> omega
    simpa using hn
  have hw : windowFlag r = true := by simp [windowFlag, lo, res, hsmall]
  have hm := List.mem_filter.mpr ⟨hrange,hw⟩
  rw [exact_window] at hm
  have hd := (List.mem_filter.mp hm).2
  simpa using hd

#print axioms prime_coverage
end ResidualNumerals
