import Mathlib

namespace VegaSparseHalfCertificate

/-- A subconvex combination of two points in the squared-radius 2/25 disk
stays in that disk. The unused coefficient belongs to the origin. -/
theorem triangle_norm_le
    (x₁ y₁ x₂ y₂ lam mu : ℝ)
    (h₁ : x₁^2 + y₁^2 ≤ (2 : ℝ)/25)
    (h₂ : x₂^2 + y₂^2 ≤ (2 : ℝ)/25)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hsum : lam+mu ≤ 1) :
    (lam*x₁+mu*x₂)^2 + (lam*y₁+mu*y₂)^2 ≤ (2 : ℝ)/25 := by
  have hrem : 0 ≤ 1-lam-mu := by linarith only [hsum]
  have hid :
      lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) -
        ((lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2) =
      lam*mu*((x₁-x₂)^2+(y₁-y₂)^2) +
        lam*(1-lam-mu)*(x₁^2+y₁^2) +
        mu*(1-lam-mu)*(x₂^2+y₂^2) := by ring
  have hnonneg :
      0 ≤ lam*mu*((x₁-x₂)^2+(y₁-y₂)^2) +
        lam*(1-lam-mu)*(x₁^2+y₁^2) +
        mu*(1-lam-mu)*(x₂^2+y₂^2) := by positivity
  have hjensen :
      (lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2 ≤
        lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) := by
    apply sub_nonneg.mp
    rw [hid]
    exact hnonneg
  calc
    (lam*x₁+mu*x₂)^2+(lam*y₁+mu*y₂)^2 ≤
        lam*(x₁^2+y₁^2)+mu*(x₂^2+y₂^2) := hjensen
    _ ≤ lam*((2 : ℝ)/25)+mu*((2 : ℝ)/25) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hlam)
        (mul_le_mul_of_nonneg_left h₂ hmu)
    _ ≤ (2 : ℝ)/25 := by linarith only [hsum]

/-- Three linear inequalities describe the triangle spanned by two
positively oriented endpoint vectors and the origin. -/
theorem triangle_norm_le_of_linear
    (x₁ y₁ x₂ y₂ u v : ℝ)
    (hdet : 0 < x₁*y₂-x₂*y₁)
    (h₁ : x₁^2+y₁^2 ≤ (2 : ℝ)/25)
    (h₂ : x₂^2+y₂^2 ≤ (2 : ℝ)/25)
    (hleft : 0 ≤ u*y₂-v*x₂)
    (hright : 0 ≤ v*x₁-u*y₁)
    (hfacet : (y₂-y₁)*u+(x₁-x₂)*v ≤ x₁*y₂-x₂*y₁) :
    u^2+v^2 ≤ (2 : ℝ)/25 := by
  let lam : ℝ := (u*y₂-v*x₂)/(x₁*y₂-x₂*y₁)
  let mu : ℝ := (v*x₁-u*y₁)/(x₁*y₂-x₂*y₁)
  have hlam : 0 ≤ lam := div_nonneg hleft (le_of_lt hdet)
  have hmu : 0 ≤ mu := div_nonneg hright (le_of_lt hdet)
  have hsum : lam+mu ≤ 1 := by
    dsimp only [lam, mu]
    rw [← add_div]
    apply (div_le_iff₀ hdet).mpr
    nlinarith only [hfacet]
  have hlamdet : lam*(x₁*y₂-x₂*y₁) = u*y₂-v*x₂ :=
    div_mul_cancel₀ _ (ne_of_gt hdet)
  have hmudet : mu*(x₁*y₂-x₂*y₁) = v*x₁-u*y₁ :=
    div_mul_cancel₀ _ (ne_of_gt hdet)
  have hu : lam*x₁+mu*x₂ = u := by
    apply mul_right_cancel₀ (ne_of_gt hdet)
    calc
      (lam*x₁+mu*x₂)*(x₁*y₂-x₂*y₁) =
          (lam*(x₁*y₂-x₂*y₁))*x₁+(mu*(x₁*y₂-x₂*y₁))*x₂ := by ring
      _ = (u*y₂-v*x₂)*x₁+(v*x₁-u*y₁)*x₂ := by rw [hlamdet, hmudet]
      _ = u*(x₁*y₂-x₂*y₁) := by ring
  have hv : lam*y₁+mu*y₂ = v := by
    apply mul_right_cancel₀ (ne_of_gt hdet)
    calc
      (lam*y₁+mu*y₂)*(x₁*y₂-x₂*y₁) =
          (lam*(x₁*y₂-x₂*y₁))*y₁+(mu*(x₁*y₂-x₂*y₁))*y₂ := by ring
      _ = (u*y₂-v*x₂)*y₁+(v*x₁-u*y₁)*y₂ := by rw [hlamdet, hmudet]
      _ = v*(x₁*y₂-x₂*y₁) := by ring
  have h := triangle_norm_le x₁ y₁ x₂ y₂ lam mu h₁ h₂ hlam hmu hsum
  simpa only [hu, hv] using h

/-- A finite sequence starting nonnegative and ending nonpositive has an
adjacent weak sign transition. No monotonicity is required. -/
theorem exists_adjacent_sign_change (f : ℕ → ℝ) :
    ∀ n : ℕ, 0 ≤ f 0 → f (n+1) ≤ 0 →
      ∃ k : ℕ, k ≤ n ∧ 0 ≤ f k ∧ f (k+1) ≤ 0 := by
  intro n
  induction n with
  | zero =>
      intro hstart hend
      exact ⟨0, le_rfl, hstart, hend⟩
  | succ n ih =>
      intro hstart hend
      by_cases hmid : f (n+1) ≤ 0
      · obtain ⟨k, hk, hkpos, hknext⟩ := ih hstart hmid
        exact ⟨k, Nat.le_trans hk (Nat.le_succ n), hkpos, hknext⟩
      · exact ⟨n+1, le_rfl, le_of_lt (lt_of_not_ge hmid), hend⟩

/-- An exact rational inscribed polygon certificate. The vertex list starts
on the nonnegative horizontal axis and ends on the nonnegative vertical axis.
Only consecutive determinants and endpoint norm bounds are required. -/
theorem polygon_norm_le
    (p q : ℕ → ℝ) (n : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpfirst : 0 ≤ p 0) (hqfirst : q 0 = 0)
    (hplast : p (n+1) = 0) (hqlast : 0 ≤ q (n+1))
    (hnorm : ∀ k : ℕ, k ≤ n+1 → (p k)^2+(q k)^2 ≤ (2 : ℝ)/25)
    (hdet : ∀ k : ℕ, k ≤ n →
      0 < p k*q (k+1)-p (k+1)*q k)
    (hfacet : ∀ k : ℕ, k ≤ n →
      (q (k+1)-q k)*u+(p k-p (k+1))*v ≤
        p k*q (k+1)-p (k+1)*q k) :
    u^2+v^2 ≤ (2 : ℝ)/25 := by
  let f : ℕ → ℝ := fun k => v*p k-u*q k
  have hstart : 0 ≤ f 0 := by
    dsimp only [f]
    rw [hqfirst]
    simp only [mul_zero, sub_zero]
    exact mul_nonneg hv hpfirst
  have hend : f (n+1) ≤ 0 := by
    dsimp only [f]
    rw [hplast]
    simp only [mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hu hqlast)
  obtain ⟨k, hk, hkpos, hknext⟩ :=
    exists_adjacent_sign_change f n hstart hend
  apply triangle_norm_le_of_linear (p k) (q k) (p (k+1)) (q (k+1)) u v
    (hdet k hk)
    (hnorm k (Nat.le_trans hk (Nat.le_succ n)))
    (hnorm (k+1) (Nat.add_le_add_right hk 1))
  · change v*p (k+1)-u*q (k+1) ≤ 0 at hknext
    linarith only [hknext]
  · exact hkpos
  · exact hfacet k hk

/-- AM--GM converts the endpoint-pair disk bound to the two-component
ordered energy bound. No sign assumptions are needed for this algebra step. -/
theorem two_component_cost_le_of_pair_norm
    (a b c r : ℝ)
    (hnorm : (a+b)^2+(c+r)^2 ≤ (2 : ℝ)/25) :
    2*a*b+2*c*r ≤ (1 : ℝ)/25 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (c-r)]

/-- Direct cost interface for a supplied polygon and linear facet guards. -/
theorem two_component_cost_le_polygon
    (p q : ℕ → ℝ) (n : ℕ) (a b c r : ℝ)
    (hab : 0 ≤ a+b) (hcr : 0 ≤ c+r)
    (hpfirst : 0 ≤ p 0) (hqfirst : q 0 = 0)
    (hplast : p (n+1) = 0) (hqlast : 0 ≤ q (n+1))
    (hnorm : ∀ k : ℕ, k ≤ n+1 → (p k)^2+(q k)^2 ≤ (2 : ℝ)/25)
    (hdet : ∀ k : ℕ, k ≤ n →
      0 < p k*q (k+1)-p (k+1)*q k)
    (hfacet : ∀ k : ℕ, k ≤ n →
      (q (k+1)-q k)*(a+b)+(p k-p (k+1))*(c+r) ≤
        p k*q (k+1)-p (k+1)*q k) :
    2*a*b+2*c*r ≤ (1 : ℝ)/25 := by
  apply two_component_cost_le_of_pair_norm
  exact polygon_norm_le p q n (a+b) (c+r) hab hcr
    hpfirst hqfirst hplast hqlast hnorm hdet hfacet

end VegaSparseHalfCertificate
