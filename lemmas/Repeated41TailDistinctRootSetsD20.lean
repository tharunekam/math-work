import Repeated41TailTwoCatalogueRootsD20
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card

namespace Repeated41TailDistinctRootSetsD20

private theorem square_multiple (d : ℕ) : 4 ^ d + 1 ∣ 16 ^ d - 1 := by
  have poweq : (16 : ℕ) ^ d = (4 ^ d)^2 := by
    rw [show (16 : ℕ) = 4 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero d (by decide : (4:ℕ) ≠ 0))
  rw [poweq, hn]
  refine ⟨n, ?_⟩
  have eq : (n + 1)^2 = (n + 1 + 1)*n + 1 := by ring
  change (n + 1)^2 - 1 = (n + 1 + 1)*n
  rw [eq]
  omega

/-- Distinct prime indices can share only 5 as a prime root. -/
theorem root_index_unique {d e p : ℕ} (hd : d.Prime) (he : e.Prime)
    (hp : p.Prime) (notfive : p ≠ 5) (left : p ∣ 4 ^ d + 1) (right : p ∣ 4 ^ e + 1) :
    d = e := by
  by_contra different
  have gcd1 : Nat.gcd d e = 1 := (Nat.coprime_primes hd he).mpr different
  have h := Nat.dvd_gcd (dvd_trans left (square_multiple d)) (dvd_trans right (square_multiple e))
  rw [Nat.pow_sub_one_gcd_pow_sub_one, gcd1] at h
  change p ∣ 3 * 5 at h
  rcases Nat.Prime.dvd_mul hp |>.mp h with three | five
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp three with one | eq
    · exact hp.ne_one one
    · subst p
      have rem : 4 ^ d % 3 = 1 := by
        rw [Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow]
        decide
      have z := Nat.mod_eq_zero_of_dvd left
      rw [Nat.add_mod, rem] at z
      contradiction
  · exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp five).elim hp.ne_one notfive

/-- Each distinct large prime index contributes two distinct non-5 prime roots.
The resulting set has exactly twice the cardinality of the chosen indices. -/
theorem two_roots_per_index (T : Finset ℕ) (indices : ∀ d ∈ T, d.Prime ∧ 2657 ≤ d) :
    ∃ S : Finset ℕ, S.card = 2 * T.card ∧
      ∀ p ∈ S, p.Prime ∧ p ≠ 5 ∧ ∃ d ∈ T, p ∣ 4 ^ d + 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert d T fresh ih =>
    have small (e : ℕ) (he : e ∈ T) := indices e (Finset.mem_insert_of_mem he)
    obtain ⟨S, card, members⟩ := ih small
    obtain ⟨hd, large⟩ := indices d (Finset.mem_insert_self d T)
    obtain ⟨p, q, diff, hp, pf, pd, hq, qf, qd⟩ :=
      Repeated41TailTwoCatalogueRootsD20.exists_two_nonfive_roots hd large
    have absent {r : ℕ} (hr : r.Prime) (rf : r ≠ 5) (rd : r ∣ 4 ^ d + 1) : r ∉ S := by
      intro mem
      obtain ⟨_, _, e, he, re⟩ := members r mem
      exact fresh ((root_index_unique hd (small e he).1 hr rf rd re).symm ▸ he)
    have pa := absent hp pf pd
    have qa := absent hq qf qd
    refine ⟨insert p (insert q S), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simpa [diff] using pa), Finset.card_insert_of_notMem qa,
        Finset.card_insert_of_notMem fresh, card]
      omega
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | rest
      · exact ⟨hp, pf, d, Finset.mem_insert_self _ _, pd⟩
      rcases Finset.mem_insert.mp rest with rfl | mem
      · exact ⟨hq, qf, d, Finset.mem_insert_self _ _, qd⟩
      obtain ⟨prime, nf, e, he, re⟩ := members r mem
      exact ⟨prime, nf, e, Finset.mem_insert_of_mem he, re⟩

#print axioms root_index_unique
#print axioms two_roots_per_index
end Repeated41TailDistinctRootSetsD20
