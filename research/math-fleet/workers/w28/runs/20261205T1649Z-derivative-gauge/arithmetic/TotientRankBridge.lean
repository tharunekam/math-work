import SharpRationalRank

namespace MathFleet.W28.TotientRationalRank

open scoped BigOperators
open SharpEulerRank

/-- Every prime occurs only once in the product over the distinct factors of `n`. -/
private theorem squarefree_radical (n : ℕ) :
    Squarefree (∏ q ∈ n.primeFactors, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree

/-- Quantitative separation from any positive reduced rational with nonsquarefree denominator.
The rank is the number of distinct primes of the original integer, including rank zero at 1.
The ordered-product estimate is the sharp rational-gap lemma above. -/
theorem sharp_totient_gap {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hbs : ¬ Squarefree b) :
    ((a : ℝ) / b) / ((((a + 1) ^ (2 ^ n.primeFactors.card) : ℕ) : ℝ) - 1) ≤
      |(n.totient : ℝ) / n - (a : ℝ) / b| := by
  classical
  let r := n.primeFactors.card
  let e : Fin r ↪o ℕ := n.primeFactors.orderEmbOfFin rfl
  have emem (i : Fin r) : e i ∈ n.primeFactors :=
    n.primeFactors.orderEmbOfFin_mem rfl i
  let p (i : ℕ) : ℕ := if hi : i < r then e ⟨i, hi⟩ else n + 2
  have hp (i : ℕ) : 2 ≤ p i := by
    by_cases hi : i < r
    · simpa only [p, dif_pos hi] using
        (Nat.prime_of_mem_primeFactors (emem ⟨i, hi⟩)).two_le
    · simp only [p, dif_neg hi]
      omega
  have hsorted : Monotone p := by
    intro i j hij
    by_cases hi : i < r
    · by_cases hj : j < r
      · simp only [p, dif_pos hi, dif_pos hj]
        exact e.monotone (show (⟨i, hi⟩ : Fin r) ≤ ⟨j, hj⟩ from hij)
      · simp only [p, dif_pos hi, dif_neg hj]
        exact (Nat.le_of_mem_primeFactors (emem ⟨i, hi⟩)).trans (by omega)
    · have hj : ¬ j < r := by omega
      simp only [p, dif_neg hi, dif_neg hj, le_refl]
  have hprod (f : ℕ → ℕ) :
      (∏ i ∈ Finset.range r, f (p i)) = ∏ q ∈ n.primeFactors, f q := by
    calc
      _ = ∏ i : Fin r, f (p i) := Finset.prod_range _
      _ = ∏ i : Fin r, f (e i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [p, dif_pos i.isLt]
      _ = ∏ q ∈ Finset.univ.map e.toEmbedding, f q :=
        (Finset.prod_map Finset.univ e.toEmbedding f).symm
      _ = _ := by
        rw [show Finset.univ.map e.toEmbedding = n.primeFactors from
          n.primeFactors.map_orderEmbOfFin_univ rfl]
  have hd : denominator p r = ∏ q ∈ n.primeFactors, q := hprod id
  have he : numerator p r = ∏ q ∈ n.primeFactors, (q - 1) := hprod (fun q => q - 1)
  have hunattained (j : ℕ) (hj : j ≤ r) :
      b * numerator p j ≠ a * denominator p j := by
    intro hit
    have hdiv : b ∣ a * denominator p j := ⟨numerator p j, hit.symm⟩
    have hprefix : denominator p j ∣ denominator p r :=
      Finset.prod_dvd_prod_of_subset _ _ p (Finset.range_mono hj)
    have hrad : b ∣ denominator p r := (hab.symm.dvd_of_dvd_mul_left hdiv).trans hprefix
    rw [hd] at hrad
    exact hbs ((squarefree_radical n).squarefree_of_dvd hrad)
  have hradpos : 0 < ∏ q ∈ n.primeFactors, q :=
    Finset.prod_pos fun q hq => Nat.pos_of_mem_primeFactors hq
  have hratio : ratio p r = (n.totient : ℝ) / n := by
    rw [ratio, he, hd]
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hradpos.ne') (Nat.cast_ne_zero.mpr hn.ne')).2
    exact_mod_cast (show (∏ q ∈ n.primeFactors, (q - 1)) * n =
      n.totient * ∏ q ∈ n.primeFactors, q from
        (Nat.mul_comm _ _).trans (Nat.totient_mul_prod_primeFactors n).symm)
  simpa only [hratio] using sharp_gap ha hb p hp hsorted r hunattained

end MathFleet.W28.TotientRationalRank
