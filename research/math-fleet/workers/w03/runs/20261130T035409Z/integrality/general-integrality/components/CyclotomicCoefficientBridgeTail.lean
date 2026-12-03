/-!
The exact coefficient bridge from normalized cyclotomic power-series units
to the finite monomial products used by the all-index parity proof.

Append after the normalized-unit, arithmetic, geometric-inverse, finite
coefficient transport, and three-exponent factor sources. This source does
not assume the cyclotomic-to-product identity as a hypothesis. It is a
candidate until the pinned Lean/Mathlib runtime accepts it.

Project: tharunekam/open-math-agents only.
-/

open scoped BigOperators

noncomputable section

namespace A086811Review

/-- One finite Euler factor, including its constant term. -/
def finiteCyclotomicFactor (n e : ℕ) (z : ℤ) : Polynomial ℤ :=
  ∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ))
    (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))

private theorem finiteCyclotomicFactor_zero (n e : ℕ) :
    finiteCyclotomicFactor n e 0 = 1 := by
  classical
  unfold finiteCyclotomicFactor
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [_root_.OMA.Research.A086811.factorCoeff]
  · intro j hj hjne
    have hj0 : (j : ℕ) ≠ 0 := by
      intro h
      exact hjne (Fin.ext h)
    simp [_root_.OMA.Research.A086811.factorCoeff, hj0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (0 : Fin (n + 1))))

/-- A part above the cutoff cannot change a coefficient through the cutoff.
This uses only the constant-one property of the factor coefficient table. -/
private theorem finiteCyclotomicFactor_coeff_of_cutoff
    (n e k : ℕ) (z : ℤ) (hne : n < e) (hk : k ≤ n) :
    (finiteCyclotomicFactor n e z).coeff k = (1 : Polynomial ℤ).coeff k := by
  have he : 0 < e := by omega
  rw [finiteCyclotomicFactor, finite_monomial_factor_coeff e n k
    (_root_.OMA.Research.A086811.factorCoeff z) he hk]
  by_cases hk0 : k = 0
  · subst k
    simp [_root_.OMA.Research.A086811.factorCoeff]
  · have hdiv : ¬ e ∣ k := by
      intro h
      have he_le : e ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
      omega
    simp [hdiv, Polynomial.coeff_one, hk0, Ne.symm hk0]

/-- Removing high divisor factors and inserting off-divisor unit factors
gives the same finite product. -/
private theorem divisor_cutoff_product_eq_interval
    {R : Type*} [CommMonoid R] (d n : ℕ) (h : ℕ → R)
    (hd : 0 < d)
    (hoff : ∀ e ∈ Finset.Icc 1 n, ¬ e ∣ d → h e = 1) :
    (∏ e ∈ d.divisors, if e ≤ n then h e else 1) =
      ∏ e ∈ Finset.Icc 1 n, h e := by
  classical
  rw [← Finset.prod_filter]
  apply Finset.prod_subset
  · intro e he
    obtain ⟨hed, hen⟩ := Finset.mem_filter.mp he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hed, hen⟩
  · intro e he henot
    apply hoff e he
    intro hed
    apply henot
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hed, Nat.ne_of_gt hd⟩,
        (Finset.mem_Icc.mp he).2⟩

private theorem product_Icc_one_eq_product_fin
    {R : Type*} [CommMonoid R] (n : ℕ) (h : ℕ → R) :
    (∏ e ∈ Finset.Icc 1 n, h e) = ∏ i : Fin n, h ((i : ℕ) + 1) := by
  classical
  symm
  refine Finset.prod_bij (fun i _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_lt : (i : ℕ) < n := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    apply Fin.ext
    omega
  · intro e he
    obtain ⟨he1, hen⟩ := Finset.mem_Icc.mp he
    refine ⟨⟨e - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change e - 1 + 1 = e
    omega
  · intro i hi
    rfl

/-- Every coefficient through the cutoff of the constant-one normalization
is given by the finite part/multiplicity grid, including cutoff zero.
Divisor membership is represented exactly by the zero-extended Möbius
exponent. No reciprocal or coefficient identity is an input hypothesis. -/
theorem normalizedCyclotomic_coeff_eq_finite_product
    (d n k : ℕ) (hd : 0 < d) (hk : k ≤ n) :
    (normalizedCyclotomic d).coeff k =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff k := by
  classical
  let f : ℕ → PowerSeries ℤ := fun e =>
    (((oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
      (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  let g : ℕ → Polynomial ℤ := fun e =>
    if e ≤ n then finiteCyclotomicFactor n e (mobiusQuotient d e) else 1
  have hfactor : ∀ e ∈ d.divisors, ∀ t ≤ n,
      PowerSeries.coeff t (f e) = (g e).coeff t := by
    intro e hed t ht
    have he : 0 < e := Nat.pos_of_mem_divisors hed
    have hedvd : e ∣ d := (Nat.mem_divisors.mp hed).1
    have hmu : mobiusQuotient d e = ArithmeticFunction.moebius (d / e) := by
      simp only [mobiusQuotient, if_pos hedvd]
    have hz : ArithmeticFunction.moebius (d / e) = -1 ∨
        ArithmeticFunction.moebius (d / e) = 0 ∨
        ArithmeticFunction.moebius (d / e) = 1 := by
      rcases ArithmeticFunction.moebius_eq_or (d / e) with h0 | h1 | hneg
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl hneg
    have hsingle := oneSubPowUnit_zpow_coeff_eq_finite_factor
      e n t (ArithmeticFunction.moebius (d / e)) he ht hz
    change PowerSeries.coeff t
        (((oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (if e ≤ n then finiteCyclotomicFactor n e (mobiusQuotient d e) else 1).coeff t
    by_cases hen : e ≤ n
    · rw [if_pos hen, hmu]
      exact hsingle
    · rw [if_neg hen]
      exact hsingle.trans (finiteCyclotomicFactor_coeff_of_cutoff n e t
        (ArithmeticFunction.moebius (d / e)) (Nat.lt_of_not_ge hen) ht)
  have htransport := powerSeries_product_coefficients_eq
    d.divisors n f g hfactor k hk
  have hproduct :
      (∏ e ∈ d.divisors, g e) =
        ∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
          (mobiusQuotient d ((i : ℕ) + 1)) := by
    calc
      (∏ e ∈ d.divisors, g e) =
          ∏ e ∈ Finset.Icc 1 n, finiteCyclotomicFactor n e (mobiusQuotient d e) := by
        apply divisor_cutoff_product_eq_interval d n
          (fun e => finiteCyclotomicFactor n e (mobiusQuotient d e)) hd
        intro e he hed
        simp only [mobiusQuotient, if_neg hed, finiteCyclotomicFactor_zero]
      _ = ∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
          (mobiusQuotient d ((i : ℕ) + 1)) :=
        product_Icc_one_eq_product_fin n
          (fun e => finiteCyclotomicFactor n e (mobiusQuotient d e))
  calc
    (normalizedCyclotomic d).coeff k =
        PowerSeries.coeff k (normalizedCyclotomic d : PowerSeries ℤ) := by simp
    _ = PowerSeries.coeff k (∏ e ∈ d.divisors, f e) := by
      rw [normalizedCyclotomic_series_eq_moebius_product d hd]
    _ = (∏ e ∈ d.divisors, g e).coeff k := htransport
    _ = (∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
        (mobiusQuotient d ((i : ℕ) + 1))).coeff k := congrArg
      (fun P : Polynomial ℤ => P.coeff k) hproduct
    _ = _ := rfl

/-- The exact coefficient grid for an ordinary cyclotomic polynomial.
Degree at least two removes the sole sign exception at cyclotomic index one. -/
theorem cyclotomic_coeff_eq_finite_product
    (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic d ℤ).coeff n =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff n := by
  rw [← normalizedCyclotomic_coeff_eq d n hn]
  exact normalizedCyclotomic_coeff_eq_finite_product d n n hd (le_refl n)

/-- A new prime above the cutoff reverses every bounded exponent. The
result is literally the two finite products used by the weighted parity
endpoint, with the ordinary cyclotomic sign convention on the left. -/
theorem cyclotomic_pair_coeff_eq_finite_products
    (d n q : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ + Polynomial.cyclotomic (d * q) ℤ).coeff n =
      ((∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) +
       (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ)))).coeff n := by
  classical
  have hproduct :
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient (d * q) ((i : ℕ) + 1)) (j : ℕ))) =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    have he : 0 < (i : ℕ) + 1 := by omega
    have heq : (i : ℕ) + 1 < q := by
      have hi_lt : (i : ℕ) < n := i.isLt
      omega
    have hqe : ¬ q ∣ (i : ℕ) + 1 := by
      intro h
      have hle : q ≤ (i : ℕ) + 1 := Nat.le_of_dvd he h
      omega
    have hflip : mobiusQuotient (d * q) ((i : ℕ) + 1) =
        -mobiusQuotient d ((i : ℕ) + 1) := by
      rw [Nat.mul_comm d q]
      exact mobiusQuotient_mul_prime hq he hqe hqd
    simp only [hflip]
  simp only [Polynomial.coeff_add]
  rw [cyclotomic_coeff_eq_finite_product d n hd hn,
    cyclotomic_coeff_eq_finite_product (d * q) n (Nat.mul_pos hd hq.pos) hn,
    hproduct]

end A086811Review

end
