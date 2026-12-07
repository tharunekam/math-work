import Mathlib.Data.Nat.Log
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

/-- Capacity per unit of square-root length. -/
noncomputable def normalizedSize (F : ℕ → ℕ) (n : ℕ) : ℝ := (F n : ℝ) / n

theorem lossRate_nonneg (F : ℕ → ℕ) (n : ℕ) : 0 ≤ lossRate F n :=
  div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

private theorem step (F : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    2 * normalizedSize F n ≤ lossRate F n + 2 * normalizedSize F (2*n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    2 * normalizedSize F n = (2*(F n : ℝ) - F (2*n)) / n + 2*normalizedSize F (2*n) := by
      unfold normalizedSize
      push_cast
      field_simp [hn'] <;> ring
    _ ≤ _ := by
      unfold lossRate
      exact add_le_add
        (div_le_div_of_nonneg_right (le_max_right (0 : ℝ) _)
          (show 0 ≤ (n : ℝ) by exact Nat.cast_nonneg n)) le_rfl

/-- The losses on a finite doubling orbit pay for the fall in normalized size. -/
theorem telescope (F : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    2 * normalizedSize F m ≤ (∑ j ∈ range k, lossRate F (2^j*m)) + 2 * normalizedSize F (2^k*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := step F (n := 2^k*m) (by positivity)
    rw [sum_range_succ, show 2^(k+1)*m = 2*(2^k*m) by rw [pow_succ]; ring]
    linarith

/-- One finite orbit segment contributes at least the reciprocal of its seed. -/
theorem orbit_at_scale {F : ℕ → ℕ}
    (upper : ∀ n : ℕ, (F n : ℝ) ≤ n + Real.sqrt n + 1)
    {p k : ℕ} (hp : 0 < p) (surplus : p+1 ≤ F p) (large : 16*p ≤ 2^k) :
    1/(p : ℝ) ≤ ∑ j ∈ range k, lossRate F (2^j*p) := by
  let B : ℕ := 2^k
  let n := B*p
  have bp : 16*p ≤ B := large
  have bp' : 16*(p : ℝ) ≤ (B : ℝ) := by exact_mod_cast bp
  have one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have pp : (p : ℝ) ≠ 0 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) := by dsimp [n,B]; positivity
  have hx : (n : ℝ) = (B : ℝ)*(p : ℝ) := by simp [n]
  have hs : Real.sqrt (n : ℝ) ≤ (B : ℝ)/4 := by
    have hsq : (n : ℝ) ≤ ((B : ℝ)/4)^2 := by
      rw [hx]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (sub_nonneg.mpr bp')]
    calc
      _ ≤ Real.sqrt (((B : ℝ)/4)^2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (by positivity)
  have start : 1 + 1/(p : ℝ) ≤ normalizedSize F p := by
    have bound : (p : ℝ)+1 ≤ (F p : ℝ) := by exact_mod_cast surplus
    apply (le_div_iff₀ (show 0 < (p : ℝ) by positivity)).2
    calc
      (1 + 1/(p : ℝ))*p = (p : ℝ)+1 := by field_simp
      _ ≤ _ := bound
  have finish : normalizedSize F n ≤ 1 + (1/(p : ℝ))/2 := by
    apply (div_le_iff₀ hn).2
    have eq : (1 + (1/(p : ℝ))/2)*(n : ℝ) = (n : ℝ)+(B : ℝ)/2 := by
      rw [hx]
      field_simp [pp] <;> ring
    rw [eq]
    linarith [upper n]
  have telescoped := telescope F hp k
  change 2*normalizedSize F p ≤ _ + 2*normalizedSize F n at telescoped
  linarith

theorem orbit_contribution {F : ℕ → ℕ}
    (upper : ∀ n : ℕ, (F n : ℝ) ≤ n + Real.sqrt n + 1)
    {p : ℕ} (hp : 0 < p) (surplus : p+1 ≤ F p) :
    ∃ k : ℕ, 1/(p : ℝ) ≤ ∑ j ∈ range k, lossRate F (2^j*p) :=
  ⟨Nat.clog 2 (16*p), orbit_at_scale upper hp surplus (Nat.le_pow_clog (by decide) _)⟩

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


/-- Primes up to X already force their harmonic mass of losses at indices
strictly below 16X². Distinct prime rays are charged only once. -/
set_option maxHeartbeats 2000000 in
theorem finite_prime_mass {F : ℕ → ℕ}
    (upper : ∀ n : ℕ, (F n : ℝ) ≤ n + Real.sqrt n + 1)
    (surplus : ∀ p : ℕ, p.Prime → p+1 ≤ F p)
    (X : ℕ) (P : Finset Nat.Primes) (bounded : ∀ p ∈ P, p.val ≤ X) :
    (∑ p ∈ P, 1/(p.val : ℝ)) ≤ ∑ n ∈ range (16*X^2), lossRate F n := by
  classical
  let k := Nat.clog 2 (16*X)
  let pairs := P ×ˢ range k
  have inside : pairs.image primeRay ⊆ range (16*X^2) := by
    intro n hn
    obtain ⟨⟨p,j⟩,mem,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hj⟩ := mem_product.mp mem
    apply mem_range.mpr
    have hpow : 2^j < 16*X := Nat.pow_lt_of_lt_clog (mem_range.mp hj)
    calc
      2^j * p.val < (16*X) * p.val := Nat.mul_lt_mul_of_pos_right hpow p.property.pos
      _ ≤ (16*X)*X := Nat.mul_le_mul_left _ (bounded p hp)
      _ = 16*X^2 := by ring
  calc
    (∑ p ∈ P, 1/(p.val : ℝ)) ≤ ∑ p ∈ P, ∑ j ∈ range k, lossRate F (2^j*p.val) := by
      apply sum_le_sum
      intro p hp
      exact orbit_at_scale upper p.property.pos (surplus p.val p.property)
        ((Nat.mul_le_mul_left 16 (bounded p hp)).trans (Nat.le_pow_clog (by decide) _))
    _ = ∑ z ∈ pairs, lossRate F (primeRay z) := (sum_product P (range k) _).symm
    _ = ∑ n ∈ pairs.image primeRay, lossRate F n := by
      rw [sum_image (fun _ _ _ _ h => primeRay_injective h)]
    _ ≤ ∑ n ∈ range (16*X^2), lossRate F n :=
      sum_le_sum_of_subset_of_nonneg inside (fun n _ _ => lossRate_nonneg F n)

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
