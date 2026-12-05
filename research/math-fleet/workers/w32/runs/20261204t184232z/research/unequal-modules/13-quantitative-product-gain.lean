namespace Fleet661

/-- A finite lower bound for the loss from replacing the factors 2p by 2p−1.
The estimate keeps the factor 2^r to within an absolute factor. -/
lemma large_split_factors_product_lower (P : Finset ℕ) (r : ℕ)
    (hr : 0 < r) (hcard : P.card = r) (hp : ∀ p ∈ P, 2*r < p) :
    3 * 2^r * (∏ p ∈ P, p) ≤ 4 * (∏ p ∈ P, (2*p - 1)) := by
  classical
  have claim (S : Finset ℕ) (hS : ∀ p ∈ S, 2*r < p) :
      (4*(r : ℝ) - S.card) * (∏ p ∈ S, (2*(p : ℝ))) ≤
        4*(r : ℝ) * (∏ p ∈ S, (2*(p : ℝ)-1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hps ih =>
      have hpl := hS p (Finset.mem_insert_self p S)
      have hpl' : 2*(r : ℝ) < (p : ℝ) := by exact_mod_cast hpl
      have hs' := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have h1 := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 2*(p : ℝ)-1 by
        have hpo : 1 ≤ p := by omega
        have hpo' : (1 : ℝ) ≤ p := by exact_mod_cast hpo
        linarith)
      have hcoeff : (4*(r : ℝ) - ((S.card : ℝ)+1))*(2*(p : ℝ)) ≤
          (4*(r : ℝ) - S.card)*(2*(p : ℝ)-1) := by
        nlinarith [show 0 ≤ (S.card : ℝ) by positivity]
      have hprod : 0 ≤ ∏ q ∈ S, (2*(q : ℝ)) :=
        Finset.prod_nonneg fun q _ => by positivity
      have h2 := mul_le_mul_of_nonneg_right hcoeff hprod
      rw [Finset.card_insert_of_notMem hps, Finset.prod_insert hps, Finset.prod_insert hps]
      push_cast
      nlinarith only [h1, h2]
  have hc := claim P hp
  rw [hcard] at hc
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc' : 3*(∏ p ∈ P, (2*(p : ℝ))) ≤ 4*(∏ p ∈ P, (2*(p : ℝ)-1)) := by
    apply (mul_le_mul_left hr').mp
    nlinarith only [hc]
  have hcast : (∏ p ∈ P, (2*(p : ℝ)-1)) = ∏ p ∈ P, ((2*p - 1 : ℕ) : ℝ) := by
    apply Finset.prod_congr rfl
    intro p hpP
    have hp0 := hp p hpP
    simp only [Nat.cast_sub (show 1 ≤ 2*p by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hcast] at hc'
  have hnat : 3*(2^r*(∏ p ∈ P, p)) ≤ 4*(∏ p ∈ P, (2*p-1)) := by exact_mod_cast hc'
  simpa only [mul_assoc] using hnat

end Fleet661
