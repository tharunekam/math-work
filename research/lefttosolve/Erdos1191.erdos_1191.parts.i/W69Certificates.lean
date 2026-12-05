import W69Compact
import W69UniformCap

/-! # One-parameter finite certificates for the critical Sidon density conjecture -/

namespace W69Certificates

/-- At each coefficient the conjecture requires an empty finite search space at some horizon. -/
theorem root_iff_finite_certificates :
    (type_of% @Erdos1191.erdos_1191.parts.i) ↔
      ∀ D : ℕ, ∃ H, ¬ W69Compact.Prefix (fun k => 2 ^ k)
        (fun k => D * (k + 1) * (2 ^ k) ^ 2) H := by
  rw [W69UniformCap.root_iff_no_uniform_cap]
  have obstruction (D : ℕ) := W69Compact.no_sequence_iff_finite_obstruction
    (fun k => 2 ^ k) (fun k => D * (k + 1) * (2 ^ k) ^ 2)
    (fun _ _ h => Nat.pow_le_pow_right (by decide) h) (fun _ => Nat.lt_two_pow_self.le)
  constructor
  · intro noCap D
    apply (obstruction D).mp
    rintro ⟨a, ha, hs, cap⟩
    exact noCap ⟨a, ha, hs, D, cap⟩
  · rintro cert ⟨a, ha, hs, D, cap⟩
    exact (obstruction D).mpr (cert D) ⟨a, ha, hs, cap⟩

/-- The zero coefficient already fails at horizon zero: two increasing marks
would both have to be zero. -/
theorem zero_coefficient_obstruction :
    ¬ W69Compact.Prefix (fun k => 2 ^ k)
      (fun k => 0 * (k + 1) * (2 ^ k) ^ 2) 0 := by
  rintro ⟨p, increasing, _, _⟩
  have h := increasing 0 1 (by decide)
  have he : p 0 = p 1 := Subsingleton.elim _ _
  exact h.ne (congrArg Fin.val he)

end W69Certificates
