import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The closed-leave square diagonal, allowing all bounded integer surpluses. -/
theorem two_square_signed_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℤ) (u : ι → ℤ)
    (hs : ∀ i j, Q i j = Q j i)
    (hd : ∀ i, Q i i = 1-u i)
    (hb : ∀ i j, i ≠ j → Q i j = 0 ∨ Q i j = 1) (i : ι) :
    (Q*Q) i i = (∑ j, Q i j)+u i*(u i-1) := by
  rw [Matrix.mul_apply]
  have h (j : ι) : Q i j * Q j i =
      Q i j + if j=i then u i*(u i-1) else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [if_pos rfl, hd]
      ring
    · rw [if_neg hj, add_zero, ← hs i j]
      rcases hb i j (Ne.symm hj) with h | h <;> rw [h] <;> norm_num
  calc
    _ = ∑ j, (Q i j + if j=i then u i*(u i-1) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      exact h j
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Linear lower supporting chord for the absolute cost on integral surpluses. -/
theorem two_square_integer_chord (c : ℝ) (z : ℤ)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    c+(1-2*c)*(z : ℝ) ≤ |c-(z : ℝ)| := by
  by_cases hz : z ≤ 0
  · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (show 0 ≤ c-(z : ℝ) by linarith)]
    have hm := mul_nonneg (show 0 ≤ 1-c by linarith)
      (show 0 ≤ -(z : ℝ) by linarith)
    nlinarith only [hm]
  · have hz1 : 1 ≤ z := by omega
    have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonpos (show c-(z : ℝ) ≤ 0 by linarith)]
    have hm := mul_nonneg hc (show 0 ≤ (z : ℝ)-1 by linarith)
    nlinarith only [hm]

private theorem two_square_affine_sum {ι : Type*} [Fintype ι]
    (w y : ι → ℝ) (a b x : ℝ)
    (hs : ∑ i, w i = 1) (hm : ∑ i, w i*y i = x) :
    (∑ i, w i*(a+b*y i)) = a+b*x := by
  calc
    _ = ∑ i, (w i*a+b*(w i*y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, hm]
      ring

/-- Full finite weighted-distribution inequality at the reduced half-integer. -/
theorem two_square_half_distribution {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℤ) (x : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1)
    (hm : ∑ i, w i*(z i : ℝ) = x) :
    (3/8 : ℝ) ≤ ∑ i, w i*|1/2-x-(z i : ℝ)| := by
  have hpos : (1/2-x)+(-1)*x ≤ ∑ i, w i*|1/2-x-(z i : ℝ)| := by
    calc
      _ = ∑ i, w i*((1/2-x)+(-1)*(z i : ℝ)) :=
        (two_square_affine_sum w (fun i => (z i : ℝ)) (1/2-x) (-1) x hs hm).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        linarith [le_abs_self (1/2-x-(z i : ℝ))]
  have hneg : (-(1/2-x))+1*x ≤ ∑ i, w i*|1/2-x-(z i : ℝ)| := by
    calc
      _ = ∑ i, w i*((-(1/2-x))+1*(z i : ℝ)) :=
        (two_square_affine_sum w (fun i => (z i : ℝ)) (-(1/2-x)) 1 x hs hm).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        linarith [neg_le_abs (1/2-x-(z i : ℝ))]
  by_cases hx : 0 ≤ x
  · by_cases hx' : x ≤ 1/2
    · let c : ℝ := 1/2-x
      have hc : 0 ≤ c := by dsimp [c]; linarith
      have hc' : c ≤ 1/2 := by dsimp [c]; linarith
      have hsum : c+(1-2*c)*x ≤ ∑ i, w i*|1/2-x-(z i : ℝ)| := by
        calc
          _ = ∑ i, w i*(c+(1-2*c)*(z i : ℝ)) :=
            (two_square_affine_sum w (fun i => (z i : ℝ)) c (1-2*c) x hs hm).symm
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (two_square_integer_chord c (z i) hc hc') (hw i)
      dsimp [c] at hsum
      nlinarith only [hsum,sq_nonneg (x-1/4)]
    · linarith
  · linarith

/-- Combining the two absolute costs bounds distance to the doubled integer. -/
theorem two_square_distance_budget (K x z L : ℝ)
    (h1 : |K-2*x| ≤ L) (h2 : |K-x-z| ≤ L) :
    |K-2*z| ≤ 3*L := by
  calc
    |K-2*z| = |-(K-2*x)+2*(K-x-z)| := by congr 1 <;> ring
    _ ≤ |-(K-2*x)|+|2*(K-x-z)| := abs_add_le _ _
    _ = |K-2*x|+2*|K-x-z| := by rw [abs_neg, abs_mul]; norm_num
    _ ≤ _ := by linarith

/-- Coprimality survives an even integral shift. -/
theorem two_square_shift_coprime (p q k : ℤ) (h : IsCoprime p q) :
    IsCoprime (p-2*k*q) q := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a,b+2*k*a,?_⟩
  linear_combination hab

/-- A product of two coprime residues is coprime to the squared denominator. -/
theorem two_square_product_coprime_sq (r s q : ℤ)
    (hr : IsCoprime r q) (hs : IsCoprime s q) :
    IsCoprime (r*s) (q^2) := by
  obtain ⟨a,b,hab⟩ := hr
  obtain ⟨c,e,hce⟩ := hs
  let w := a*r*e+c*s*b+b*e*q
  have h : (a*c)*(r*s)+w*q=1 := by
    calc
      _ = (a*r+b*q)*(c*s+e*q) := by dsimp [w]; ring
      _ = 1 := by rw [hab,hce]; norm_num
  refine ⟨(1+w*q)*(a*c),w*w,?_⟩
  have h1 : (a*c)*(r*s)=1-w*q := by linarith only [h]
  calc
    _ = (1+w*q)*((a*c)*(r*s))+(w*q)^2 := by ring
    _ = 1 := by rw [h1]; ring

/-- A reduced square denominator cannot represent a nonintegral half-integer. -/
theorem two_square_reduced_denominator_gap (p q z : ℤ)
    (hq : 0 < q) (hc : IsCoprime p (q^2)) :
    2*p ≠ (2*z+1)*q^2 := by
  intro heq
  obtain ⟨a,b,hab⟩ := hc
  have h : 2 = q^2*(a*(2*z+1)+2*b) := by
    calc
      2 = 2*(a*p+b*q^2) := by rw [hab]; norm_num
      _ = a*(2*p)+2*b*q^2 := by ring
      _ = _ := by rw [heq]; ring
  have hk : 0 < a*(2*z+1)+2*b := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) hn
    linarith only [h,hn']
  have hk1 : 1 ≤ a*(2*z+1)+2*b := by omega
  have hq2 : q^2 ≤ 2 := by
    have hnon := mul_nonneg (sq_nonneg q)
      (show 0 ≤ a*(2*z+1)+2*b-1 by omega)
    nlinarith only [h,hnon]
  have hq1 : q=1 := by
    by_contra hn
    have hh : 2 ≤ q := by omega
    have hh' := mul_nonneg (show 0 ≤ q-2 by omega) (show 0 ≤ q+2 by omega)
    nlinarith only [hq2,hh']
  subst q
  norm_num at heq
  omega

/-- The rational square-gap product never equals a nonintegral half-integer. -/
theorem two_square_rational_gap_exact (p q k l z : ℤ)
    (hq : 0 < q) (hc : IsCoprime p q) :
    2*((p-2*k*q)*(p-2*l*q)) ≠ (2*z+1)*q^2 := by
  exact two_square_reduced_denominator_gap _ q z hq
    (two_square_product_coprime_sq _ _ q
      (two_square_shift_coprime p q k hc) (two_square_shift_coprime p q l hc))

end Erdos552

#print axioms Erdos552.two_square_signed_diagonal
#print axioms Erdos552.two_square_integer_chord
#print axioms Erdos552.two_square_half_distribution
#print axioms Erdos552.two_square_distance_budget
#print axioms Erdos552.two_square_shift_coprime
#print axioms Erdos552.two_square_product_coprime_sq
#print axioms Erdos552.two_square_reduced_denominator_gap
#print axioms Erdos552.two_square_rational_gap_exact
