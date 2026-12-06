import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Harmonic mass of losses under doubling for a capacity function with a
Lindström upper bound and a one-mark surplus at every prime square. -/

namespace W866.HarmonicDoubling

open Finset
open scoped BigOperators

/-- Normalized loss in passing from a square of side n to one of side 2n. -/
noncomputable def lossRate (F : ℕ → ℕ) (n : ℕ) : ℝ :=
  max 0 (2 * (F n : ℝ) - F (2*n)) / (n : ℝ)

private noncomputable def ratio (F : ℕ → ℕ) (n : ℕ) : ℝ := (F n : ℝ) / n

theorem lossRate_nonneg (F : ℕ → ℕ) (n : ℕ) : 0 ≤ lossRate F n :=
  div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

private theorem step (F : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    2 * ratio F n ≤ lossRate F n + 2 * ratio F (2*n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    2 * ratio F n = (2*(F n : ℝ) - F (2*n)) / n + 2*ratio F (2*n) := by
      unfold ratio
      push_cast
      field_simp [hn'] <;> ring
    _ ≤ _ := add_le_add_right
      (div_le_div_of_nonneg_right (le_max_right 0 _) (Nat.cast_nonneg n)) _

/-- The losses on a finite doubling orbit pay for the fall in normalized size. -/
theorem telescope (F : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    2 * ratio F m ≤ (∑ j ∈ range k, lossRate F (2^j*m)) + 2 * ratio F (2^k*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := step F (n := 2^k*m) (by positivity)
    rw [sum_range_succ, show 2^(k+1)*m = 2*(2^k*m) by rw [pow_succ]; ring]
    linarith

/-- One finite orbit segment contributes at least the reciprocal of its seed. -/
theorem orbit_contribution {F : ℕ → ℕ}
    (upper : ∀ n : ℕ, (F n : ℝ) ≤ n + Real.sqrt n + 1)
    {p : ℕ} (hp : 0 < p) (surplus : p+1 ≤ F p) :
    ∃ k : ℕ, 1/(p : ℝ) ≤ ∑ j ∈ range k, lossRate F (2^j*p) := by
  let k := 16*p
  let B : ℕ := 2^k
  let n := B*p
  have bp : 16*p ≤ B := (show k < 2^k from Nat.lt_two_pow_self).le
  have bp' : 16*(p : ℝ) ≤ (B : ℝ) := by exact_mod_cast bp
  have one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have pp : (p : ℝ) ≠ 0 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) := by dsimp [n,B]; positivity
  have hx : (n : ℝ) = (B : ℝ)*(p : ℝ) := by simp [n]
  have hs : Real.sqrt (n : ℝ) ≤ (B : ℝ)/4 := by
    have hsq : (n : ℝ) ≤ ((B : ℝ)/4)^2 := by
      rw [hx]
      nlinarith [mul_nonneg (Nat.cast_nonneg (R := ℝ) B) (sub_nonneg.mpr bp')]
    calc
      _ ≤ Real.sqrt (((B : ℝ)/4)^2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (by positivity)
  have start : 1 + 1/(p : ℝ) ≤ ratio F p := by
    have bound : (p : ℝ)+1 ≤ (F p : ℝ) := by exact_mod_cast surplus
    apply (le_div_iff₀ (show 0 < (p : ℝ) by positivity)).2
    calc
      (1 + 1/(p : ℝ))*p = (p : ℝ)+1 := by field_simp
      _ ≤ _ := bound
  have finish : ratio F n ≤ 1 + (1/(p : ℝ))/2 := by
    apply (div_le_iff₀ hn).2
    have eq : (1 + (1/(p : ℝ))/2)*(n : ℝ) = (n : ℝ)+(B : ℝ)/2 := by
      rw [hx]
      field_simp [pp] <;> ring
    rw [eq]
    linarith [upper n]
  have telescoped := telescope F hp k
  change 2*ratio F p ≤ _ + 2*ratio F n at telescoped
  exact ⟨k, by linarith⟩

private def primeRay (z : Nat.Primes × ℕ) : ℕ := 2^z.2 * z.1.val

private theorem primeRay_injective : Function.Injective primeRay := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  change 2^i * p.val = 2^j * q.val at h
  have only_two {r s i j : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
      (eq : 2^i*r = 2^j*s) : r = 2 := by
    have hd : r ∣ 2^j*s := eq ▸ dvd_mul_left r (2^i)
    rcases hr.dvd_mul.mp hd with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)
    · exact (ne ((Nat.prime_dvd_prime_iff_eq hr hs).mp hd)).elim
  have pq : p.val = q.val := by
    by_contra ne
    exact ne ((only_two p.property q.property ne h).trans
      (only_two q.property p.property (Ne.symm ne) h.symm).symm)
  have eq : p = q := Subtype.ext pq
  subst q
  have hij : 2^i = 2^j := Nat.eq_of_mul_eq_mul_right p.property.pos h
  have e : i = j := by
    rcases lt_trichotomy i j with lt | e | gt
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) lt).ne hij).elim
    · exact e
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) gt).ne hij.symm).elim
  cases e
  rfl

/-- A square-root upper error and prime surpluses force non-summable
normalized doubling losses. No asymptotic lower bound for all n is assumed. -/
theorem not_summable_lossRate {F : ℕ → ℕ}
    (upper : ∀ n : ℕ, (F n : ℝ) ≤ n + Real.sqrt n + 1)
    (surplus : ∀ p : ℕ, p.Prime → p+1 ≤ F p) : ¬ Summable (lossRate F) := by
  intro h
  let w : Nat.Primes × ℕ → ℝ := fun z => lossRate F (primeRay z)
  have hs : Summable w := h.comp_injective primeRay_injective
  have hparts := (summable_prod_of_nonneg (f := w) (fun z => lossRate_nonneg F _)).mp hs
  apply Nat.Primes.not_summable_one_div
  apply Summable.of_nonneg_of_le (fun p => by positivity) _ hparts.2
  intro p
  obtain ⟨k,hk⟩ := orbit_contribution upper p.property.pos (surplus p.val p.property)
  exact hk.trans ((hparts.1 p).sum_le_tsum (range k) (fun _ _ => lossRate_nonneg F _))

end W866.HarmonicDoubling
