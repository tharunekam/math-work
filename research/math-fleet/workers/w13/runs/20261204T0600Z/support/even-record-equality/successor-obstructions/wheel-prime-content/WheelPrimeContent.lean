import Mathlib
namespace W13WheelPrimeContent
def tau (m : ℕ) : ℕ := m.divisors.card
theorem distinguished_wheel_prime_content
    {q s n : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2)
    (hqW : q ∣ 360360) (hW : 360360 ∣ n) (hs : 0 < s)
    (htau : tau (q * s^2) = 2 * tau (s^2))
    (hscore : q * s^2 + tau (q * s^2) = n + 2) :
    q ∣ tau (s^2) - 1 := by
  have hn : q ∣ n := hqW.trans hW
  have hnmod : n % q = 0 := Nat.mod_eq_zero_of_dvd hn
  have hmod : (2 * tau (s^2)) % q = 2 % q := by
    have heq := congrArg (fun x : ℕ => x % q) hscore
    rw [htau] at heq
    simpa [Nat.add_mod, Nat.mul_mod, hnmod] using heq
  have hpos : 0 < tau (s^2) := by
    unfold tau
    apply Finset.card_pos.mpr
    refine ⟨1, Nat.mem_divisors.mpr ?_⟩
    exact ⟨Nat.one_dvd _, pow_ne_zero 2 hs.ne'⟩
  have hdiv : q ∣ 2 * tau (s^2) - 2 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hsub : 2 * tau (s^2) - 2 = 2 * (tau (s^2) - 1) := by omega
  rw [hsub] at hdiv
  rcases hq.dvd_mul.mp hdiv with hq2 | hresult
  · have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
    have hqge : 2 ≤ q := hq.two_le
    omega
  · exact hresult
#print axioms distinguished_wheel_prime_content
end W13WheelPrimeContent
