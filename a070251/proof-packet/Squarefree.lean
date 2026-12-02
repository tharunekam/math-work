import Common
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic

namespace A070251

/-- A prime input has no unrelated factors. -/
theorem a_of_prime {n : ℕ} (hp : n.Prime) : a n = 1 := by
  have hempty : S n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
    obtain ⟨⟨hkpos, hkn⟩, hg, hnd⟩ := mem_S.mp hk
    have hnk : ¬n ∣ k := fun h => hnd (Nat.le_antisymm hkn (Nat.le_of_dvd hkpos h) ▸ dvd_refl n)
    have hcop : k.gcd n = 1 := (hp.coprime_iff_not_dvd.mpr hnk).symm
    omega
  simp [a, hempty]

/-- If n = d*m with m at least 5, the two largest proper multiples of d
both lie strictly between n/2 and n. -/
theorem square_dvd_of_factorization (d m : ℕ) (hd : 2 ≤ d) (hm : 5 ≤ m) :
    d * d ∣ a (d * m) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hx : d * (t + 4) ∈ S (d * (5 + t)) :=
    mem_of_large_factor hd (dvd_mul_right ..) (dvd_mul_right ..)
      (by nlinarith) (by nlinarith [Nat.zero_le (d*t)])
  have hy : d * (t + 3) ∈ S (d * (5 + t)) :=
    mem_of_large_factor hd (dvd_mul_right ..) (dvd_mul_right ..)
      (by nlinarith) (by nlinarith [Nat.zero_le (d*t)])
  exact dvd_trans (mul_dvd_mul (dvd_mul_right d (t+4)) (dvd_mul_right d (t+3)))
    (two_factors_dvd hx hy (by nlinarith))

/-- The only squarefree value greater than one in A070251 is six. -/
theorem squarefree_clause (n : ℕ) (hgt : 1 < a n) (hsq : Squarefree (a n)) : a n = 6 := by
  by_cases small : n ≤ 16
  · have finite_check : ∀ k : Fin 17, a k.val = 1 ∨ a k.val = 6 ∨ 4 ∣ a k.val := by
      decide
    rcases finite_check ⟨n, by omega⟩ with h | h | h
    · exact (hgt.ne' h).elim
    · exact h
    · exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two h).elim
  by_cases hp : n.Prime
  · simp [a_of_prime hp] at hgt
  let d := n.minFac
  let m := n / d
  have hd : 2 ≤ d := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hdm : d ≤ m := Nat.minFac_le_div (by omega) hp
  have heq : d * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm : 5 ≤ m := by
    by_contra! h
    have : d * m ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdiv : d*d ∣ a n := heq ▸ square_dvd_of_factorization d m hd hm
  have : d = 1 := Nat.isUnit_iff.mp (hsq d hdiv)
  omega

theorem a_eight : a 8 = 6 := by decide

theorem a_nine : a 9 = 6 := by decide

theorem six_squarefree : Squarefree (6 : ℕ) := by
  intro d h
  have hle : d * d ≤ 6 := Nat.le_of_dvd (by decide) h
  have hd : d ≤ 2 := by
    by_contra! hlarge
    have : 3 * 3 ≤ d * d := Nat.mul_le_mul hlarge hlarge
    omega
  interval_cases d <;> norm_num at *

end A070251
