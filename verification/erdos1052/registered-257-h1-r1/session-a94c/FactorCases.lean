import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Squarefree

/-! A squarefree natural number with two distinct prime divisors is either their
product or has at least three distinct prime divisors. -/

namespace Level19Cofactor

theorem factor_cases_of_squarefree {Q : ℕ} (hs : Squarefree Q)
    (hd : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Q ∧ q ∣ Q) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ Q = p * q) ∨
      (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
        p ∣ Q ∧ q ∣ Q ∧ r ∣ Q) := by
  obtain ⟨p, q, hp, hq, hpq, hpd, hqd⟩ := hd
  have hcard : 2 ≤ Q.primeFactors.card := by
    exact Finset.one_lt_card_iff.mpr
      ⟨p, q, Nat.mem_primeFactors.mpr ⟨hp, hpd, hs.ne_zero⟩,
        Nat.mem_primeFactors.mpr ⟨hq, hqd, hs.ne_zero⟩, hpq⟩
  rcases hcard.eq_or_lt with htwo | hthree
  · left
    obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp htwo.symm
    have hu : u.Prime := Nat.prime_of_mem_primeFactors (n := Q) (by simp [hset])
    have hv : v.Prime := Nat.prime_of_mem_primeFactors (n := Q) (by simp [hset])
    have hprod : Q = u * v := by
      rw [← Nat.prod_primeFactors_of_squarefree hs, hset, Finset.prod_pair huv]
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, hu, hv, h, hprod⟩
    · exact ⟨v, u, hv, hu, h, hprod.trans (Nat.mul_comm u v)⟩
  · right
    let f : Fin 3 ↪o ℕ := Q.primeFactors.orderEmbOfCardLe hthree
    have hm (i : Fin 3) : f i ∈ Q.primeFactors :=
      Q.primeFactors.orderEmbOfCardLe_mem hthree i
    exact ⟨f 0, f 1, f 2, Nat.prime_of_mem_primeFactors (hm 0),
      Nat.prime_of_mem_primeFactors (hm 1), Nat.prime_of_mem_primeFactors (hm 2),
      f.strictMono (by decide : (0 : Fin 3) < 1), f.strictMono (by decide : (1 : Fin 3) < 2),
      Nat.dvd_of_mem_primeFactors (hm 0), Nat.dvd_of_mem_primeFactors (hm 1),
      Nat.dvd_of_mem_primeFactors (hm 2)⟩

end Level19Cofactor
