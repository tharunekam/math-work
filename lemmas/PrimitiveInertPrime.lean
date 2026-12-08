import Init

/-!
# Anisotropy of the binary norm at a modulus three modulo four

The only power-law input is Fermat's congruence for nonzero residues.
At a prime this input is the standard little theorem. In the pinned
Mathlib, `ZMod.pow_card_sub_one_eq_one` in
`Mathlib/FieldTheory/Finite/Basic.lean` gives its field formulation.
-/

namespace PrimitiveSelector

private theorem pairedSquares {q a b : Nat} (h : q ∣ a+b) : a^2 % q = b^2 % q := by
  have ha : q ∣ a^2 + a*b := by
    simpa only [Nat.pow_two, Nat.mul_add] using Nat.dvd_trans h (Nat.dvd_mul_left (a+b) a)
  have hb : q ∣ b^2 + a*b := by
    simpa [Nat.pow_two, Nat.mul_add, Nat.mul_comm, Nat.add_comm] using
      Nat.dvd_trans h (Nat.dvd_mul_left (a+b) b)
  have eq := (Nat.mod_eq_zero_of_dvd ha).trans (Nat.mod_eq_zero_of_dvd hb).symm
  obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp eq
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

private theorem oddSum {q a b : Nat} (h : q ∣ a+b) (k : Nat) :
    q ∣ a^(2*k+1) + b^(2*k+1) := by
  have eq : (a^2)^k % q = (b^2)^k % q := by
    rw [Nat.pow_mod (a^2), pairedSquares h, ← Nat.pow_mod]
  have mul : (a^2)^k * a % q = (b^2)^k * a % q := by
    rw [Nat.mul_mod ((a^2)^k), eq, ← Nat.mul_mod]
  have goal : ((a^2)^k*a+(b^2)^k*b)%q = ((b^2)^k*(a+b))%q := by
    rw [Nat.mul_add, Nat.add_mod, mul, ← Nat.add_mod]
  have div := Nat.dvd_trans h (Nat.dvd_mul_left (a+b) ((b^2)^k))
  rw [Nat.pow_succ a, Nat.pow_succ b, Nat.pow_mul, Nat.pow_mul]
  exact Nat.dvd_of_mod_eq_zero (goal.trans (Nat.mod_eq_zero_of_dvd div))

/-- A modulus congruent to three modulo four that satisfies Fermat's
congruence divides each coordinate of any binary norm it divides. -/
theorem inertPrimeAnisotropy {q : Nat} (residue : q%4 = 3)
    (fermat : ∀ z : Nat, ¬ q ∣ z → z^(q-1)%q = 1)
    (x y : Nat) (hnorm : q ∣ x^2+y^2) : q ∣ x ∧ q ∣ y := by
  let k := q/4
  have shape := Nat.mod_add_div q 4
  have exponent : 2*(2*k+1) = q-1 := by dsimp [k]; omega
  have qlarge : 2 < q := by omega
  have both := oddSum hnorm k
  rw [← Nat.pow_mul, ← Nat.pow_mul, exponent] at both
  have combined := Nat.mod_eq_zero_of_dvd both
  rw [Nat.add_mod] at combined
  have alternatives (z : Nat) : z^(q-1)%q = 0 ∨ z^(q-1)%q = 1 := by
    by_cases hz : q ∣ z
    · left
      have e : q-1 = (q-2)+1 := by omega
      rw [e, Nat.pow_succ]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hz (Nat.dvd_mul_left _ _))
    · exact Or.inr (fermat z hz)
  have small : x^(q-1)%q + y^(q-1)%q < q := by
    rcases alternatives x with ax | ax <;> rcases alternatives y with ay | ay <;> omega
  rw [Nat.mod_eq_of_lt small] at combined
  constructor
  · apply Decidable.byContradiction
    intro hx
    have := fermat x hx
    omega
  · apply Decidable.byContradiction
    intro hy
    have := fermat y hy
    omega

#print axioms inertPrimeAnisotropy

end PrimitiveSelector
