/-! Arithmetic used to lift a forbidden exponent residue to every odd multiple. -/
namespace Uniform53

/-- The residue equal to half the modulus consists exactly of the odd multiples
of that half. The identity also holds at zero with Lean's natural-number modulus. -/
theorem half_modulus_iff_odd_multiple (e m : Nat) :
    e % (2 * m) = m ↔ ∃ j : Nat, e = m * (2 * j + 1) := by
  have rearrange (j : Nat) : m * (2*j+1) = m + (2*m)*j := by
    simp [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
  constructor
  · intro h
    refine ⟨e / (2 * m), ?_⟩
    have split := Nat.mod_add_div e (2 * m)
    rw [h] at split
    exact split.symm.trans (rearrange _).symm
  · rintro ⟨j, rfl⟩
    cases m with
    | zero => simp
    | succ m =>
      rw [rearrange, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      omega

/-- An excluded residue rules out each odd multiple, at every dyadic level. -/
theorem exclude_odd_multiples_at_level (e k d : Nat)
    (h : e % (2 * (2 ^ k * d)) ≠ 2 ^ k * d) (j : Nat) :
    e ≠ 2 ^ k * d * (2 * j + 1) := by
  intro he
  exact h ((half_modulus_iff_odd_multiple e (2 ^ k * d)).mpr ⟨j, he⟩)

end Uniform53

#print axioms Uniform53.half_modulus_iff_odd_multiple
#print axioms Uniform53.exclude_odd_multiples_at_level
