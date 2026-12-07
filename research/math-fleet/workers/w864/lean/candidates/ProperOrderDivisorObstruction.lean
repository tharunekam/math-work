import OMAStatements.S_mse_3336724
import Mathlib.Data.Nat.Factors

namespace MathFleet.W864

private theorem product_one_of_factors (g : ℕ) (xs : List ℕ)
    (h : ∀ q ∈ xs, q ≡ 1 [MOD g]) : xs.prod ≡ 1 [MOD g] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun q hq => h q (List.mem_cons_of_mem x hq))
    simpa only [List.prod_cons, one_mul] using hx.mul hxs

/-- Removing the prime powers at full order leaves a complementary factor A.
Every nontrivial divisor of the full order fails to divide some local order in A. -/
theorem proper_order_divisor_obstruction
    (k A B d g : ℕ) (e : ℕ → ℕ)
    (splitN : k ^ 4 + 1 = 2 * A * B) (hd : d ∣ k ^ 4) (hg : g ∣ d)
    (hlarge : 1 < g) (full : B ≡ 1 [MOD d])
    (localOne : ∀ q : ℕ, q.Prime → q ∣ A → q ≡ 1 [MOD e q]) :
    ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ ¬g ∣ e q := by
  by_contra noWitness
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at splitN
  have hA : A ≡ 1 [MOD g] := by
    have hlist := product_one_of_factors g A.primeFactorsList (by
      intro q hq
      have hp := Nat.prime_of_mem_primeFactorsList hq
      have hdiv := Nat.dvd_of_mem_primeFactorsList hq
      have ge : g ∣ e q := by
        by_contra hn
        exact noWitness ⟨q, hp, hdiv, hn⟩
      exact (localOne q hp hdiv).of_dvd ge)
    simpa only [Nat.prod_primeFactorsList hA0] using hlist
  have hB : B ≡ 1 [MOD g] := full.of_dvd hg
  have hzero : k ^ 4 ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (dvd_trans hg hd)
  have hone : k ^ 4 + 1 ≡ 1 [MOD g] := by
    simpa only [zero_add] using hzero.add (Nat.ModEq.refl 1)
  have htwo : 2 * A * B ≡ 2 [MOD g] := by
    simpa only [mul_one] using ((Nat.ModEq.refl 2).mul hA).mul hB
  rw [splitN] at hone
  have bad : g ∣ 1 :=
    (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp (hone.symm.trans htwo)
  have bound := Nat.le_of_dvd (by decide : 0 < 1) bad
  omega

end MathFleet.W864
