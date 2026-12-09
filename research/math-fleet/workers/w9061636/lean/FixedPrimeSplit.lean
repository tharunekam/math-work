import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace BealCM

/-- Enlarge a requested modulus by the fixed coefficient primes, and separate
its 2- and 3-primary factors from those supporting X. -/
theorem split_modulus {m : ℕ} (hm : 0 < m) :
    ∃ i j b : ℕ, m ∣ (2 ^ (i + 1) * 3 ^ (j + 1)) * b ∧ 2755 ∣ b ∧
      0 < b ∧ Nat.Coprime 6 b := by
  let i := m.factorization 2
  let n := ordCompl[2] m
  let j := n.factorization 3
  let d := ordCompl[3] n
  have hn : 0 < n := Nat.ordCompl_pos 2 hm.ne'
  have hd : 0 < d := Nat.ordCompl_pos 3 hn.ne'
  have hm2 : 2 ^ i * n = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hn3 : 3 ^ j * d = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have d2 : Nat.Coprime 2 d := (Nat.coprime_ordCompl Nat.prime_two hm.ne').coprime_dvd_right
    (Nat.ordCompl_dvd n 3)
  have d3 : Nat.Coprime 3 d := Nat.coprime_ordCompl Nat.prime_three hn.ne'
  have db : Nat.Coprime 6 d := d2.mul_left d3
  refine ⟨i,j,2755*d,⟨16530,?_⟩,dvd_mul_right _ _,by positivity,
    (by decide : Nat.Coprime 6 2755).mul_right db⟩
  calc
    (2 ^ (i + 1) * 3 ^ (j + 1)) * (2755 * d) =
        (2 ^ i * (3 ^ j * d)) * 16530 := by rw [pow_succ, pow_succ]; ring
    _ = m * 16530 := by rw [hn3,hm2]

theorem smooth_totient_coprime {p : ℕ} (hp : p.Prime) (hmin : 113 ≤ p) (i j : ℕ) :
    p.Coprime (2 ^ (i + 1) * 3 ^ (j + 1)).totient := by
  have p2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have p3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have h23 := ((by decide : Nat.Coprime 2 3).pow_left (i+1)).pow_right (j+1)
  rw [Nat.totient_mul h23, Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_three]
  change p.Coprime (2 ^ i * 1 * (3 ^ j * 2))
  simpa using (p2.pow_right i).mul_right ((p3.pow_right j).mul_right p2)

#print axioms split_modulus
#print axioms smooth_totient_coprime
end BealCM
