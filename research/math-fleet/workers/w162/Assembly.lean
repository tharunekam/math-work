namespace Stormer

theorem odd_prime_solution (x y p : ℕ) (hp : p.Prime) (ho : Odd p)
    (h : x ^ 2 + 1 = 2 * y ^ p) : x = 1 := by
  obtain ⟨z, u, hz⟩ := extract_gaussian_power h
  obtain ⟨a, b, he, hlin, hsum, hx⟩ := normalize_extracted ho z u hz
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := ho
    omega
  have hb := binomial_rigidity p hp hp2 a b he hlin hsum
  subst b
  have ha : a = 1 := by simpa only [mul_zero, add_zero] using hlin
  subst a
  change ((1 : GaussianInt) ^ p).re - ((1 : GaussianInt) ^ p).im = (x : ℤ) ∨
    ((1 : GaussianInt) ^ p).re - ((1 : GaussianInt) ^ p).im = -(x : ℤ) at hx
  simp only [one_pow, Zsqrtd.one_re, Zsqrtd.one_im, sub_zero] at hx
  omega

end Stormer

-- Credit: @tharunekam. Størmer's odd-exponent result and Ljunggren's quartic
-- theorem are classical. The target is from @7fff-zip's reduction #179876.
theorem OMA.solution : OMA.R_oeis_a323748_R1.H2 := by
  exact Stormer.classify_exponents RefactorableFC.LjunggrenProof.ljunggren
    Stormer.odd_prime_solution
