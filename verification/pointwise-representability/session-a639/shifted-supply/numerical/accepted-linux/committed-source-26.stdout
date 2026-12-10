import Mathlib

/-!
# Arithmetic eligibility for prime-power digit lifting

The core peeling construction and its original mathematical attribution belong
to session 91c7b2. Session sess-20261210-0100-a62e contributes these separate
arithmetic bridges. They preserve earlier congruences, bound the lifted
representatives, prove joint injectivity, and show that a charged congruence
class can forbid at most one digit.

The last result uses coprimality and does not assume that the radix is prime.
It supplies the arithmetic uniqueness premise for the existing abstract digit
count. It does not assert the full peeling induction or multiplicative-order
certification.
-/

namespace SunDigitArithmeticA62e

/-- Adding a multiple of the current period preserves each divisor congruence. -/
theorem lift_mod_eq {m N b t : ℕ} (hm : m ∣ N) :
    (b + t * N) % m = b % m := by
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hm,
    Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

/-- Every previously avoided divisor congruence stays avoided after a digit lift. -/
theorem lift_avoids_of_avoids {m N b t r : ℕ} (hm : m ∣ N)
    (hb : b % m ≠ r % m) :
    (b + t * N) % m ≠ r % m := by
  rwa [lift_mod_eq hm]

/-- A reduced base and an in-range digit lift into the enlarged period. -/
theorem bounded_lift {N q b t : ℕ} (hb : b < N) (ht : t < q) :
    b + t * N < q * N := by
  calc
    b + t * N < N + t * N := Nat.add_lt_add_right hb _
    _ = (t + 1) * N := by ring
    _ ≤ q * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt ht)

/-- Equality of lifted reduced bases determines both the base and the digit. -/
theorem lift_eq_iff {N b c t u : ℕ} (hN : 0 < N)
    (hb : b < N) (hc : c < N) :
    b + t * N = c + u * N ↔ b = c ∧ t = u := by
  constructor
  · intro h
    have hbc : b = c := by
      have hmod := congrArg (fun k : ℕ => k % N) h
      simpa only [lift_mod_eq (dvd_refl N), Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt hc] using hmod
    subst c
    exact ⟨rfl, Nat.mul_right_cancel hN (Nat.add_left_cancel h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The joint base-and-digit parametrization is injective. -/
theorem joint_lift_injective {N q : ℕ} (hN : 0 < N) :
    Function.Injective (fun p : Fin N × Fin q => p.1.val + p.2.val * N) := by
  intro p z h
  obtain ⟨hb, ht⟩ := (lift_eq_iff hN p.1.isLt z.1.isLt).mp h
  exact Prod.ext (Fin.ext hb) (Fin.ext ht)

/-- A digit lift as a bounded representative of the enlarged period. -/
def finLift (N q : ℕ) (p : Fin N × Fin q) : Fin (q * N) :=
  ⟨p.1.val + p.2.val * N, bounded_lift p.1.isLt p.2.isLt⟩

/-- The bounded lift has the intended natural value. -/
@[simp]
theorem finLift_val (N q : ℕ) (p : Fin N × Fin q) :
    (finLift N q p).val = p.1.val + p.2.val * N := rfl

/-- The bounded lift is jointly injective in the reduced base and the digit. -/
theorem finLift_injective {N q : ℕ} (hN : 0 < N) :
    Function.Injective (finLift N q) := by
  intro p z h
  apply joint_lift_injective hN
  exact congrArg Fin.val h

/-- Distinct in-range digits have distinct charged residues when the quotient is coprime. -/
theorem digit_eq_of_lift_mod_eq {N q d b t u : ℕ}
    (hd : 0 < d) (hdN : d ∣ N) (hcop : Nat.Coprime q (N / d))
    (ht : t < q) (hu : u < q)
    (h : (b + t * N) % (q * d) = (b + u * N) % (q * d)) :
    t = u := by
  have h0 : b + t * N ≡ b + u * N [MOD q * d] := h
  have h1 : t * N ≡ u * N [MOD q * d] :=
    Nat.ModEq.add_left_cancel' b h0
  have h2 : (t * (N / d)) * d ≡ (u * (N / d)) * d [MOD q * d] := by
    simpa only [Nat.mul_assoc, Nat.div_mul_cancel hdN] using h1
  have h3 : t * (N / d) ≡ u * (N / d) [MOD q] :=
    Nat.ModEq.mul_right_cancel' (Nat.ne_of_gt hd) h2
  have h4 : t ≡ u [MOD q] :=
    Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one h3
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] using h4

/-- The charged-residue function is injective on the finite digit type. -/
theorem digit_residue_injective {N q d : ℕ}
    (hd : 0 < d) (hdN : d ∣ N) (hcop : Nat.Coprime q (N / d)) (b : ℕ) :
    Function.Injective (fun t : Fin q => (b + t.val * N) % (q * d)) := by
  intro t u h
  apply Fin.ext
  exact digit_eq_of_lift_mod_eq hd hdN hcop t.isLt u.isLt h

/-- Any one charged congruence class contains at most one in-range digit lift. -/
theorem at_most_one_bad_digit {N q d b r t u : ℕ}
    (hd : 0 < d) (hdN : d ∣ N) (hcop : Nat.Coprime q (N / d))
    (ht : t < q) (hu : u < q)
    (htbad : (b + t * N) % (q * d) = r % (q * d))
    (hubad : (b + u * N) % (q * d) = r % (q * d)) :
    t = u :=
  digit_eq_of_lift_mod_eq hd hdN hcop ht hu (htbad.trans hubad.symm)

/-- Finite-range version of charged-class uniqueness for the abstract digit count. -/
theorem bad_digit_unique_on_range {N q d : ℕ}
    (hd : 0 < d) (hdN : d ∣ N) (hcop : Nat.Coprime q (N / d)) (b r : ℕ) :
    ∀ t ∈ Finset.range q, ∀ u ∈ Finset.range q,
      (b + t * N) % (q * d) = r % (q * d) →
      (b + u * N) % (q * d) = r % (q * d) → t = u := by
  intro t ht u hu htbad hubad
  exact at_most_one_bad_digit hd hdN hcop
    (Finset.mem_range.mp ht) (Finset.mem_range.mp hu) htbad hubad

end SunDigitArithmeticA62e
