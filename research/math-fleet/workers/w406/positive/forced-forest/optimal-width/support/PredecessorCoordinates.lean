import MathFleet.W406.PredecessorSupport
import Mathlib.Data.Nat.Factorization.Defs

/-! The successor prime determines the powers of two and three used in
TheBarLab's registered edge. These recover the remaining coordinates. -/
open Finset

namespace MathFleet.W406.PredecessorSupport

private theorem factorization_zero {U : Finset ℕ} {q : ℕ} (hq : Nat.Prime q)
    (small : q ≤ 3) (factors : ∀ r ∈ U, Nat.Prime r ∧ 3 < r) :
    (∏ r ∈ U, r).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  obtain ⟨r, hr, div⟩ :=
    (hq.prime.dvd_finsetProd_iff (S := U) (fun n : ℕ => n)).mp hd
  have eq : q = r := (Nat.prime_dvd_prime_iff_eq hq (factors r hr).1).mp div
  have large := (factors r hr).2
  omega

theorem recover_powers {p k j : ℕ} {U : Finset ℕ}
    (factors : ∀ r ∈ U, Nat.Prime r ∧ 3 < r)
    (value : 2^k * 3^j * (∏ r ∈ U, r) = p+1) :
    (p+1).factorization 2 = k ∧ (p+1).factorization 3 = j := by
  have ht : (2:ℕ)^k ≠ 0 := pow_ne_zero k (by decide)
  have hh : (3:ℕ)^j ≠ 0 := pow_ne_zero j (by decide)
  have hp : (∏ r ∈ U, r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => (factors r hr).1.ne_zero)
  have formula : (p+1).factorization =
      (Finsupp.single 2 k + Finsupp.single 3 j) + (∏ r ∈ U,r).factorization := by
    rw [← value, Nat.factorization_mul (mul_ne_zero ht hh) hp,
        Nat.factorization_mul ht hh, Nat.prime_two.factorization_pow,
        Nat.prime_three.factorization_pow]
  have h₂ := factorization_zero Nat.prime_two (by decide) factors
  have h₃ := factorization_zero Nat.prime_three (by decide) factors
  constructor <;> simp [formula, Finsupp.single_apply, h₂, h₃]

def undo (level c D : ℕ) (Y : Finset ℕ) (p : ℕ) : ℕ × ℕ × ℕ × Finset ℕ :=
  (level+1, c+(p+1).factorization 3, D/2^((p+1).factorization 2), predecessor Y p)

theorem undo_registered {level b p c D k j : ℕ} {X U : Finset ℕ}
    (factors : ∀ r ∈ X, Nat.Prime r ∧ 3 < r) (bounded : ∀ r ∈ X, r ≤ b)
    (sub : U ∈ X.powerset) (above : b < p) (hj : j ≤ c)
    (candidate : 2^k * 3^j * (∏ r ∈ U, r) - 1 = p) :
    undo level (c-j) (D*2^k) (insert p (X \ U)) p = (level+1,c,D,X) := by
  have e := of_registered factors bounded sub above candidate
  have membership := Finset.mem_powerset.mp sub
  have eq : 2^k * 3^j * (∏ r ∈ U, r) = p+1 := by omega
  obtain ⟨two, three⟩ := recover_powers (fun r hr => factors r (membership hr)) eq
  simp [undo, two, three, e.recover, Nat.sub_add_cancel hj]

#print axioms recover_powers
#print axioms undo_registered
end MathFleet.W406.PredecessorSupport
