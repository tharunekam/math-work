import FullCycle
import Mathlib.Order.Lattice.Nat

namespace A226014

/-- The full cycle through 1 forces every proper divisor of n to equal 1. -/
theorem prime_of_full_cycle (n c : ℕ) (hn : 1 < n) (hnc : n = 2 * c + 1)
    (hr : (oddStep n)^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep n)^[k] 1 ≠ 1) : n.Prime := by
  refine Nat.prime_def_lt.mpr ⟨by omega, ?_⟩
  intro t ht hd
  have hodd : t % 2 = 1 := by
    by_contra h
    have he : 2 ∣ t := by omega
    have hbad := dvd_trans he hd
    omega
  have hc := full_cycle_coprime n c hn hnc hr hm t ht hodd
  change t.gcd n = 1 at hc
  rwa [Nat.gcd_eq_left hd] at hc

/-- The exact registered cycle alternative proves primality whenever n ≡ 3 mod 4.
The base-10 hypothesis plays no role in this case. -/
theorem prime_of_cycle_mod_four (n : ℕ) (hn : 1 < n) (hmod : n % 4 = 3)
    (ratio : ∃ x : ℕ, 0 < x ∧ n - 1 =
      sInf {k : ℕ | 0 < k ∧ (fun t : ℕ =>
        (t + n) / 2 ^ (t + n).factorization 2)^[k] 1 = 1} * 2 ^ x) :
    n.Prime := by
  let S : Set ℕ := {k | 0 < k ∧ (oddStep n)^[k] 1 = 1}
  obtain ⟨x, hx, he⟩ := ratio
  change n - 1 = sInf S * 2 ^ x at he
  have hxone : x = 1 := by
    by_contra hx'
    have hpow : 4 ∣ (2 : ℕ) ^ x := Nat.pow_dvd_pow 2 (by omega : 2 ≤ x)
    have h4 : 4 ∣ n - 1 := by
      rw [he]
      exact dvd_mul_of_dvd_right hpow _
    omega
  rw [hxone, pow_one] at he
  have hnc : n = 2 * sInf S + 1 := by omega
  have nonempty : S.Nonempty := by
    by_contra h
    have empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [empty, Nat.sInf_empty] at hnc
    omega
  have mem : 0 < sInf S ∧ (oddStep n)^[sInf S] 1 = 1 := Nat.sInf_mem nonempty
  refine prime_of_full_cycle n (sInf S) hn hnc mem.2 ?_
  intro k hk hlt hr
  have hmem : k ∈ S := ⟨hk, hr⟩
  exact (Nat.not_lt_of_ge (Nat.sInf_le hmem)) hlt

end A226014

#print axioms A226014.prime_of_cycle_mod_four
