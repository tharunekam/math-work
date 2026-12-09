module

public import Init

@[expose] public section

namespace PartitionTailProgression

/-- Unboundedness in coprime arithmetic progressions gives unbounded
multipliers in the progression one below a multiple of m. -/
theorem negative_residue_multipliers (P : Nat → Prop)
    (dirichlet : ∀ (N q a : Nat), q ≠ 0 → a.Coprime q →
      ∃ p : Nat, N < p ∧ P p ∧ p % q = a % q)
    (m : Nat) (hm : 0 < m) (B : Nat) :
    ∃ k : Nat, B < k ∧ P (k * m - 1) := by
  have hcop : (m - 1).Coprime m := by
    cases m with
    | zero => omega
    | succ t => simp [Nat.Coprime]
  obtain ⟨p, hlarge, hp, hmod⟩ := dirichlet (B * m) m (m - 1) (by omega) hcop
  have hrem : p % m = m - 1 := hmod.trans (Nat.mod_eq_of_lt (by omega))
  have hdiv := Nat.div_add_mod p m
  rw [hrem, Nat.mul_comm m (p / m)] at hdiv
  have hkm : (p / m + 1) * m = p + 1 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hBk : B < p / m + 1 := by
    by_cases hle : p / m + 1 ≤ B
    · have := Nat.mul_le_mul_right m hle
      omega
    · omega
  exact ⟨p / m + 1, hBk, by simpa [hkm] using hp⟩

#print axioms negative_residue_multipliers

end PartitionTailProgression
