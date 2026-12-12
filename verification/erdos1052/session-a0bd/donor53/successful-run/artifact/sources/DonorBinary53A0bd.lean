import Binary26Supplier
import DonorBalance5f75
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-
The binary component cannot donate the exceptional prime 53 in the stripped
Euler balance, for arbitrary exponents and arbitrary finite prime support.

Session: sess-20261211-2244-a0bd.
The exponent-26 factorization appears in Charles R. Wall, Fibonacci Quarterly
25 (1987), p. 313. The all-exponent forced pair and its certificates are reused
unchanged from Binary26Supplier. The original unique-repeated-53 consequence
is recorded in UnitaryBinary53 and the accompanying binary53 research note.
The squarefree three-adic budget is reused unchanged from DonorBalance5f75,
due to sess-20261209-0445-5f75. This module supplies the pure-balance transport.
-/

namespace DonorBinary53A0bd

private theorem component_prime_mem {a j b r : ℕ} (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) =
      2 ^ b * 53 ^ j * (∏ p ∈ S, p))
    (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53)
    (hrbin : r ∣ 2 ^ a + 1) : r ∈ S := by
  have rhs := dvd_mul_of_dvd_left hrbin (∏ p ∈ S, (1 + p))
  rw [bal] at rhs
  rcases hr.dvd_mul.mp rhs with head | tail
  · rcases hr.dvd_mul.mp head with power | power
    · exact False.elim (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (hr.dvd_of_dvd_pow power)))
    · exact False.elim (hr53 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 53)).mp
        (hr.dvd_of_dvd_pow power)))
  · obtain ⟨p, hp, hrp⟩ := (hr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp tail
    have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr (pr p hp)).mp hrp
    exact heq.symm ▸ hp

/-- No binary donor at 53 is compatible with the exact stripped balance.
The exponent has either parity, and the finite prime support has no size bound. -/
theorem no_binary_donor_53 {a j b : ℕ} (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime)
    (bal : (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) =
      2 ^ b * 53 ^ j * (∏ p ∈ S, p)) :
    ¬ 53 ∣ 2 ^ a + 1 := by
  intro hit
  have hit' : 53 ∣ 1 + 2 ^ a := by
    simpa only [Nat.add_comm 1] using hit
  obtain ⟨five, endpoint⟩ := Binary26Supplier.forced_pair hit'
  have five' : 5 ∣ 2 ^ a + 1 := by
    simpa only [Nat.add_comm 1] using five
  have endpoint' : 1613 ∣ 2 ^ a + 1 := by
    simpa only [Nat.add_comm 1] using endpoint
  have h5 : 5 ∈ S :=
    component_prime_mem S pr bal (by decide) (by decide) (by decide) five'
  have h1613 : 1613 ∈ S :=
    component_prime_mem S pr bal (by norm_num : Nat.Prime 1613) (by decide) (by decide) endpoint'
  have h5erase : 5 ∈ S.erase 1613 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  have left : 3 ∣ ∏ p ∈ S.erase 1613, (1 + p) :=
    (by decide : 3 ∣ 1 + 5).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p) h5erase)
  have both : 3 * 3 ∣ (∏ p ∈ S.erase 1613, (1 + p)) * (1 + 1613) :=
    Nat.mul_dvd_mul left (by decide : 3 ∣ 1 + 1613)
  rw [S.prod_erase_mul (fun p : ℕ => 1 + p) h1613] at both
  have nine : 9 ∣ ∏ p ∈ S, (1 + p) := both
  exact DonorBalance5f75.nine_not_dvd_balance S (by decide : Nat.Prime 53)
    (by decide : 53 ≠ 3) pr bal (dvd_mul_of_dvd_right nine _)

end DonorBinary53A0bd
