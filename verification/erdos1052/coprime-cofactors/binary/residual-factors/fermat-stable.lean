import Mathlib.FieldTheory.Finite.Basic


namespace BinaryResidualFactors

def A (t : Nat) : Nat := 2^t - 2^((t+1)/2) + 1
def Braw (t : Nat) : Nat := 2^t + 2^((t+1)/2) + 1
def B (t : Nat) : Nat := Braw t / 5


end BinaryResidualFactors

namespace ExtendedSeed53

/-- Compute the remainder by removing one hexadecimal digit of the exponent at each step. -/
def powSteps (m b : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | f+1, e => ((powSteps m b f (e/16))^16 * b^(e%16)) % m

theorem powSteps_spec (m b : Nat) : ∀ f e : Nat, e < 16^f → powSteps m b f e = b^e % m
  | 0, e, bound => by
    have h : e = 0 := by rw [Nat.pow_zero] at bound; omega
    subst e
    rfl
  | f+1, e, bound => by
    have smaller : e / 16 < 16 ^ f := by rw [Nat.pow_succ] at bound; omega
    rw [powSteps, powSteps_spec m b f (e/16) smaller]
    rw [Nat.mul_mod ((b^(e/16)%m)^16) (b^(e%16)) m, ← Nat.pow_mod, ← Nat.mul_mod,
        ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (e/16) 16, Nat.div_add_mod]


end ExtendedSeed53


namespace BinaryResidualFermat

open BinaryResidualFactors

def residuals : List Nat := [A 2657, B 2657, A 3761, B 3761]

private def fermatCheck (c : Nat) : Bool :=
  decide (3 < c) && (decide (c-1 < 16^941) &&
    decide (ExtendedSeed53.powSteps c 3 941 (c-1) ≠ 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem four_checked : residuals.all fermatCheck = true := by decide +kernel

/-- Base 3 witnesses failure of Fermat's congruence for both factors of each residual. -/
theorem four_fermat_failures {c : Nat} (hc : c ∈ residuals) :
    3 < c ∧ 3^(c-1)%c ≠ 1 := by
  have h := (List.all_eq_true.mp four_checked) c hc
  simp only [fermatCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [← ExtendedSeed53.powSteps_spec c 3 941 (c-1) h.2.1]
  exact h.2.2

end BinaryResidualFermat


namespace BinaryResidualFermat

/-- Both normalized Aurifeuillian factors at each of 2657 and 3761 are composite. -/
theorem four_not_prime {c : ℕ} (hc : c ∈ residuals) : ¬c.Prime := by
  obtain ⟨h3, fails⟩ := four_fermat_failures hc
  intro hp
  have cop : Nat.Coprime 3 c := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_gt h3) (Nat.le_of_dvd (by decide : 0 < 3) h)))
  have fermat := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at fermat
  apply fails
  change 3^(c-1) % c = 1 % c at fermat
  simpa [Nat.mod_eq_of_lt (by omega : 1 < c)] using fermat

end BinaryResidualFermat

#print axioms BinaryResidualFermat.four_fermat_failures
#print axioms BinaryResidualFermat.four_not_prime
