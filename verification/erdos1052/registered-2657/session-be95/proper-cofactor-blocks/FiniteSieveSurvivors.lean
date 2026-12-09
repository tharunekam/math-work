module
prelude
public import FiniteSieveArithmetic
public import CofactorDirichlet
public import CanonicalR1
public import Init.RCases

@[expose] public section
namespace Residual2657

/-- Fixed modular tests that admit the index 2657 admit arbitrarily large
prime proper cofactors with the same residues. This statement concerns indices;
it does not assert existence of a corresponding unitary-perfect number. -/
theorem prime_survivors (M B : Nat) (pos : 0<M) :
    ∃ k : Nat, B<k ∧ Nat.Prime k ∧ k%8=1 ∧ k%2657=1 ∧ k%3761=1 ∧
      ∀ d : Nat, d∣M → (2657*k)%d=2657%d ∧ (d∣2657*k ↔ d∣2657) := by
  let C := 8*2657*3761
  let L := C*M
  have Lpos : 0<L := Nat.mul_pos (by decide : 0<8*2657*3761) pos
  have unit : Nat.Coprime 1 L := by simp [Nat.Coprime]
  obtain ⟨k,large,prime,congruent⟩ := CofactorDirichlet.prime_gt B (Nat.ne_of_gt Lpos) unit
  have one : k%L=1%L := congruent
  have cdiv : C∣L := Nat.dvd_mul_right C M
  have mdiv : M∣L := Nat.dvd_mul_left M C
  have at8 := reduce_mod one (Nat.dvd_trans (by decide : 8∣8*2657*3761) cdiv)
  have at2657 := reduce_mod one (Nat.dvd_trans (by decide : 2657∣8*2657*3761) cdiv)
  have at3761 := reduce_mod one (Nat.dvd_trans (by decide : 3761∣8*2657*3761) cdiv)
  refine ⟨k,large,prime,at8,at2657,at3761,?_⟩
  intro d divides
  have residue := scaled_eq (reduce_mod one (Nat.dvd_trans divides mdiv))
  exact ⟨residue,by rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,residue]⟩
end Residual2657

#print axioms Residual2657.prime_survivors
