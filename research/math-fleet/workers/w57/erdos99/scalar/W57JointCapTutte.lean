import Mathlib

/-! Abstract scalar interfaces for JOINT-CAP-TUTTE-BUDGET.md.
All geometric and matching estimates are explicit assumptions here.
These declarations do not assert the Erdős 99 root. -/

namespace W57.JointCapTutte

theorem joint_budget {n m b Q S U h c eps : ℝ}
    (hQ : 0 ≤ Q) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hcount : n - 3 * m ≤ 3 * b + Q * S)
    (habs : 6 * h ≤ Q * c * eps)
    (harea : c * eps * b + 2 * h * S ≤ U) :
    2 * h * (n - 3 * m) ≤ Q * U := by
  calc
    2 * h * (n - 3 * m) ≤ 2 * h * (3 * b + Q * S) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 6 * h * b + Q * (2 * h * S) := by ring
    _ ≤ (Q * c * eps) * b + Q * (2 * h * S) :=
      by linarith [mul_le_mul_of_nonneg_right habs hb]
    _ = Q * (c * eps * b + 2 * h * S) := by ring
    _ ≤ Q * U := mul_le_mul_of_nonneg_left harea hQ

theorem cap_square_lower {x : ℝ}
    (hx : x ≤ ((1001 : ℝ) / 1000) ^ 2) :
    16 * ((143 : ℝ) / 1000) ^ 2 * x < 4 / 3 - x := by
  linarith

theorem absorption_constant :
    (6 : ℝ) * (143 / 1000) < (200 / 14) * (17 / 270) := by
  norm_num

theorem explicit_ratios {D r : ℝ} (hD : 240000 ≤ D) (hr : r ≤ 1) :
    (1000 / 2002 : ℝ) * (1 + r / D) < 1 / 2 ∧
    (100 / 143 : ℝ) * (1 + r / D) < 7 / 10 ∧
    (1000 / 1287 : ℝ) * (1 + r / D) < 11 / 14 ∧
    (120 / 143 : ℝ) * (1 + r / D) < 16 / 19 := by
  have hDp : 0 < D := by linarith
  have ht : r / D ≤ (1 : ℝ) / 240000 := by
    apply (div_le_iff₀ hDp).2
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem disk_shortening_polynomial {D a r : ℝ}
    (hD : 240000 ≤ D) (ha : (99 : ℝ) / 40 ≤ a)
    (hr : 4 * r ≤ (231 : ℝ) / 100) (hr2 : 4 * r ^ 2 ≤ 4 / 3) :
    (D + 2 * r) ^ 2 < (D - 3 / 40) ^ 2 * (1 + a / D) := by
  have hDp : 0 < D := by linarith
  have hc : (3 : ℝ) / 200 ≤ 99 / 40 - 2 * (3 / 40) - 4 * r := by linarith
  have hmain := mul_le_mul_of_nonneg_right hc (le_of_lt hDp)
  have hsmall : 0 ≤ ((3 : ℝ) / 40) ^ 2 * (99 / 40) / D := by positivity
  have hexpand :
      (D - 3 / 40) ^ 2 * (1 + (99 / 40 : ℝ) / D) - (D + 2 * r) ^ 2 =
        (99 / 40 - 2 * (3 / 40) - 4 * r) * D +
          ((3 : ℝ) / 40) ^ 2 - 2 * (3 / 40) * (99 / 40) +
          ((3 : ℝ) / 40) ^ 2 * (99 / 40) / D - 4 * r ^ 2 := by
    field_simp [ne_of_gt hDp] <;> ring
  have hstrict : (D + 2 * r) ^ 2 <
      (D - 3 / 40) ^ 2 * (1 + (99 / 40 : ℝ) / D) := by
    linarith
  have hmono : (1 + (99 / 40 : ℝ) / D) ≤ 1 + a / D :=
    by linarith [div_le_div_of_nonneg_right ha (le_of_lt hDp)]
  exact lt_of_lt_of_le hstrict
    (mul_le_mul_of_nonneg_left hmono (sq_nonneg (D - 3 / 40)))

/-! Exact rational constants for ANGULAR-CAP-MISSING-DEGREE.md.
The geometric estimate is not formalized here. -/
theorem angular_cap_constants :
    ((1732 : ℝ) / 1000)^2 < 3 ∧
    3 < ((1733 : ℝ) / 1000)^2 ∧
    (497 : ℝ) / 1000 ≤ 2 - (3/2)*(1+1/1200)^2 ∧
    (1 : ℝ) - 3*(1732/1000)/(2*(22/7)) < 174/1000 ∧
    ((186 : ℝ) / 1000) < (323/1000)*(1732/1000)/3 ∧
    (6 : ℝ)*(143/1000) < (65/14)*(186/1000) := by
  norm_num

theorem explicit_ratios_78000 {D r : ℝ} (hD : 78000 ≤ D) (hr : r ≤ 1) :
    (1000 / 2002 : ℝ) * (1 + r / D) < 1 / 2 ∧
    (100 / 143 : ℝ) * (1 + r / D) < 7 / 10 ∧
    (1000 / 1287 : ℝ) * (1 + r / D) < 11 / 14 ∧
    (120 / 143 : ℝ) * (1 + r / D) < 16 / 19 := by
  have hDp : 0 < D := by linarith
  have ht : r / D ≤ (1 : ℝ) / 78000 := by
    apply (div_le_iff₀ hDp).2
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem disk_shortening_polynomial_78000 {D a r : ℝ}
    (hD : 78000 ≤ D) (ha : (99 : ℝ) / 40 ≤ a)
    (hr : 4 * r ≤ (231 : ℝ) / 100) (hr2 : 4 * r ^ 2 ≤ 4 / 3) :
    (D + 2 * r) ^ 2 < (D - 3 / 40) ^ 2 * (1 + a / D) := by
  have hDp : 0 < D := by linarith
  have hc : (3 : ℝ) / 200 ≤ 99 / 40 - 2 * (3 / 40) - 4 * r := by linarith
  have hmain := mul_le_mul_of_nonneg_right hc (le_of_lt hDp)
  have hsmall : 0 ≤ ((3 : ℝ) / 40) ^ 2 * (99 / 40) / D := by positivity
  have hexpand :
      (D - 3 / 40) ^ 2 * (1 + (99 / 40 : ℝ) / D) - (D + 2 * r) ^ 2 =
        (99 / 40 - 2 * (3 / 40) - 4 * r) * D +
          ((3 : ℝ) / 40) ^ 2 - 2 * (3 / 40) * (99 / 40) +
          ((3 : ℝ) / 40) ^ 2 * (99 / 40) / D - 4 * r ^ 2 := by
    field_simp [ne_of_gt hDp] <;> ring
  have hstrict : (D + 2 * r) ^ 2 <
      (D - 3 / 40) ^ 2 * (1 + (99 / 40 : ℝ) / D) := by
    linarith
  have hmono : (1 + (99 / 40 : ℝ) / D) ≤ 1 + a / D :=
    by linarith [div_le_div_of_nonneg_right ha (le_of_lt hDp)]
  exact lt_of_lt_of_le hstrict
    (mul_le_mul_of_nonneg_left hmono (sq_nonneg (D - 3 / 40)))


/-! Hull-cap residual interfaces. The geometric area budget and incidence
count remain hypotheses. No assertion of the unrestricted conjecture. -/
theorem hull_cap_absorption {n m B S Q eps c U b delta gamma : ℝ}
    (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hcount : n - 3 * m ≤ B / 2 + Q * S)
    (habs : (1 : ℝ) / 2 ≤ Q * eps)
    (harea : c * eps * B + c * S + gamma * b + delta ≤ U) :
    c * (n - 3 * m) + Q * (gamma * b + delta) ≤ Q * U := by
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left habs hc) hB
  calc
    c * (n - 3 * m) + Q * (gamma * b + delta) ≤
        c * (B / 2 + Q * S) + Q * (gamma * b + delta) :=
      by linarith only [mul_le_mul_of_nonneg_left hcount hc]
    _ ≤ Q * (c * eps * B + c * S + gamma * b + delta) := by
      nlinarith only [ht]
    _ ≤ Q * U := mul_le_mul_of_nonneg_left harea hQ

theorem hull_cap_constants :
    ((1732 : ℝ) / 1000)^2 < 3 ∧
    3 < ((173206 : ℝ) / 100000)^2 ∧
    ((5 : ℝ) / 8)^2 < 1 / 2 ∧
    (314159 : ℝ) / 900000 - (173206 / 100000) / 6
       - 2 * (23 / 80) / 1200 > 599 / 10000 ∧
    (1 : ℝ) - (23 / 500) * (1732 / 1000)
       - (599 / 10000) * (1732 / 1000) / (22 / 7)
       + (7 / 3) / 9600 < 888 / 1000 ∧
    (5 / 16 : ℝ) / (1733 / 1000) + 4 * (23 / 500)
      + 4 * (599 / 10000) / (22 / 7) - 2 * (21 / 100) > 1 / 50 := by
  norm_num

theorem hull_matching_ratios {f : ℝ} (hf : f ≤ 888 / 1000) :
    (1 - (1 / 16 : ℝ) * f / (23 / 160)) / 3 > 51 / 250 ∧
    (1 - (1 / 14 : ℝ) * f / (23 / 160)) / 3 > 93 / 500 ∧
    (1 - (1 / 10 : ℝ) * f / (23 / 160)) / 3 > 1 / 8 ∧
    (1 - (1 / 9 : ℝ) * f / (23 / 160)) / 3 > 1 / 10 ∧
    (1 - (1 / 8 : ℝ) * f / (23 / 160)) / 3 > 3 / 40 ∧
    (1 - (17 / 125 : ℝ) * f / (23 / 160)) / 3 > 1 / 19 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

theorem hull_shortening_polynomial {D a L R : ℝ}
    (hD : 9600 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 5 / 2)
    (hR : R ≤ 4) (hlin : (1 : ℝ) / 50 ≤ a - L - 2 * (21 / 100)) :
    D^2 + L * D + R < (D - 21 / 100)^2 * (1 + a / D) := by
  have hDp : 0 < D := by linarith
  have hmain := mul_le_mul_of_nonneg_right hlin (le_of_lt hDp)
  have hsmall : 0 ≤ ((21 : ℝ) / 100)^2 * a / D := by positivity
  have hexpand :
      (D - 21 / 100)^2 * (1 + a / D) - (D^2 + L * D + R) =
        (a - L - 2 * (21 / 100)) * D +
          ((21 : ℝ) / 100)^2 - 2 * (21 / 100) * a +
          ((21 : ℝ) / 100)^2 * a / D - R := by
    field_simp [ne_of_gt hDp] <;> ring
  linarith

end W57.JointCapTutte

/-! Scalar interfaces for the strict affine-isolation handoff.
The finite-placement, positive-definite square root, supporting hyperplane,
and original-core geometric arguments remain separate written mathematics. -/

namespace W57.StrictAffine

theorem normalized_ratio_le_one {t a b : ℝ}
    (ht : 0 < t) (hden : 0 < 1 + t * a) (hba : b ≤ a) :
    (1 + t * b) / (1 + t * a) ≤ 1 := by
  apply (div_le_iff₀ hden).2
  linarith [mul_le_mul_of_nonneg_left hba (le_of_lt ht)]

theorem normalized_ratio_eq_one {t a b : ℝ}
    (ht : 0 < t) (hden : 0 < 1 + t * a) :
    (1 + t * b) / (1 + t * a) = 1 ↔ b = a := by
  rw [div_eq_iff (ne_of_gt hden)]
  constructor
  · intro he
    have hprod : t * (b - a) = 0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht))
  · intro hb
    subst b
    ring

/-- A nonconstant real affine line has at most two parameters on the unit circle. -/
theorem line_circle_three_parameters {x y u v s t w : ℝ}
    (hd : 0 < u^2 + v^2)
    (hs : (x+s*u)^2 + (y+s*v)^2 = 1)
    (ht : (x+t*u)^2 + (y+t*v)^2 = 1)
    (hw : (x+w*u)^2 + (y+w*v)^2 = 1) :
    s = t ∨ s = w ∨ t = w := by
  by_cases hst : s = t
  · exact Or.inl hst
  by_cases hsw : s = w
  · exact Or.inr (Or.inl hsw)
  have e1 : (s-t)*((u^2+v^2)*(s+t)+2*(x*u+y*v)) = 0 := by
    linear_combination hs - ht
  have e2 : (s-w)*((u^2+v^2)*(s+w)+2*(x*u+y*v)) = 0 := by
    linear_combination hs - hw
  have h1 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hst)
  have h2 := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hsw)
  have e3 : (t-w)*(u^2+v^2) = 0 := by linear_combination h1 - h2
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right (ne_of_gt hd))))

/-- The normalized squared diameter grows at least linearly in eigenvalue anisotropy
when the strict directional margin and the extremal-distance estimate are supplied. -/
theorem affine_ratio_growth {m M D hi lo eta : ℝ}
    (hm : 0 < m) (hhi : 0 < hi) (hmhi : m ≤ hi)
    (hlo : lo ≤ hi) (heta : 0 ≤ eta)
    (hmax : D^2 * (m + ((hi-lo)/2)*eta) ≤ M) :
    D^2 * (1 + eta/2 * (1-lo/hi)) ≤ M/m := by
  let c : ℝ := D^2 * ((hi-lo)/2)*eta
  have hgap : 0 ≤ hi-lo := sub_nonneg.mpr hlo
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hdiv : c/hi ≤ c/m :=
    (div_le_div_iff₀ hhi hm).2 (mul_le_mul_of_nonneg_left hmhi hc)
  have hsum : D^2*m+c ≤ M := by
    dsimp [c]
    nlinarith only [hmax]
  calc
    D^2 * (1 + eta/2 * (1-lo/hi)) = D^2 + c/hi := by
      dsimp [c]
      field_simp [ne_of_gt hhi] <;> ring
    _ ≤ D^2 + c/m := by linarith only [hdiv]
    _ ≤ M/m := by
      apply (le_div_iff₀ hm).2
      calc
        (D^2 + c/m)*m = D^2*m+c := by
          field_simp [ne_of_gt hm] <;> ring
        _ ≤ M := hsum

end W57.StrictAffine


/-! Scalar interfaces for CORE-MIDPOINT-STRAIN.md. The geometric diameter
pair construction, finite convex hull separation and equilibrium extraction
are not asserted here. -/
namespace W57.CoreMidpoint

/-- Two disjoint diameter pairs: the difference of consistently oriented
chord vectors has squared norm at least two. -/
theorem disjoint_diameter_vector_gap {D x y u v s t : ℝ}
    (hu : u^2 + v^2 = D^2) (hs : s^2 + t^2 = D^2)
    (hf1 : (x+(u+s)/2)^2 + (y+(v+t)/2)^2 ≤ D^2)
    (hf2 : (x-(u+s)/2)^2 + (y-(v+t)/2)^2 ≤ D^2)
    (hn1 : 1 ≤ (x+(u-s)/2)^2 + (y+(v-t)/2)^2)
    (hn2 : 1 ≤ (x-(u-s)/2)^2 + (y-(v-t)/2)^2) :
    2 ≤ (u-s)^2 + (v-t)^2 := by
  nlinarith only [hu, hs, hf1, hf2, hn1, hn2]

/-- Exact numerator for the derivative of a pair's squared separation
under the radial cubic velocity, using midpoint and displacement. -/
theorem radial_cubic_numerator (x y u v : ℝ) :
    u * (((x+u/2)^2+(y+v/2)^2)*(x+u/2) -
         ((x-u/2)^2+(y-v/2)^2)*(x-u/2)) +
    v * (((x+u/2)^2+(y+v/2)^2)*(y+v/2) -
         ((x-u/2)^2+(y-v/2)^2)*(y-v/2)) =
    (u^2+v^2)*(x^2+y^2) + (u^2+v^2)^2/4 + 2*(x*u+y*v)^2 := by
  ring

theorem outer_stress_mass {D p : ℝ} (hD : 0 < D)
    (h : (D^2-1)/4 ≤ (1-p)*(3*D^2/16)+p*D^2) :
    (D^2-4)/(13*D^2) ≤ p := by
  apply (div_le_iff₀ (by positivity : 0 < 13*D^2)).2
  nlinarith only [h]

theorem midpoint_constants :
    (49/100 : ℝ) - (49/100)^3/6 > 47/100 ∧
    (26/100 : ℝ) - (26/100)^3/6 > 1/4 := by
  norm_num

/-- At a first-order tie, a strict imaginary-square gap gives strict
squared pair-length ordering for every positive perturbation parameter. -/
theorem tied_quadratic_ratio {t h i j : ℝ} (ht : 0 < t) (hij : j^2 < i^2) :
    (1+t*h)^2 + (t*j)^2 < (1+t*h)^2 + (t*i)^2 := by
  have hh := mul_lt_mul_of_pos_left hij (sq_pos_of_pos ht)
  nlinarith only [hh]

end W57.CoreMidpoint


/-! Abstract interfaces for STRESS-CONVEX-PROJECTION-COVER.md.
The projection variational hypotheses and equilibrium weights are inputs,
not new assertions of geometric stress existence. -/
namespace W57.ConvexProjection

open scoped BigOperators

/-- The two nearest-point variational inequalities imply firm monotonicity
in planar coordinates. -/
theorem projection_monotonicity {x₁ x₂ y₁ y₂ p₁ p₂ q₁ q₂ : ℝ}
    (hx : (x₁-p₁)*(q₁-p₁)+(x₂-p₂)*(q₂-p₂) ≤ 0)
    (hy : (y₁-q₁)*(p₁-q₁)+(y₂-q₂)*(p₂-q₂) ≤ 0) :
    (p₁-q₁)^2+(p₂-q₂)^2 ≤
      (x₁-y₁)*(p₁-q₁)+(x₂-y₂)*(p₂-q₂) := by
  nlinarith only [hx, hy]

/-- If the nonnegative contact rates equal one on a family H, equilibrium
bounds that family's weight by the uniform upper bound on diameter rates. -/
theorem stress_capacity {E F : Type*} (es h : Finset E) (fs : Finset F)
    (α a : E → ℝ) (β b : F → ℝ) (c : ℝ)
    (hsub : h ⊆ es)
    (ha : ∀ e ∈ es, 0 ≤ α e) (hr : ∀ e ∈ es, 0 ≤ a e)
    (hone : ∀ e ∈ h, a e = 1)
    (hb : ∀ f ∈ fs, 0 ≤ β f) (hupper : ∀ f ∈ fs, b f ≤ c)
    (hnorm : ∑ f ∈ fs, β f = 1)
    (heq : (∑ e ∈ es, α e * a e) = ∑ f ∈ fs, β f * b f) :
    (∑ e ∈ h, α e) ≤ c := by
  classical
  calc
    (∑ e ∈ h, α e) = ∑ e ∈ h, α e * a e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hone e he, mul_one]
    _ ≤ ∑ e ∈ es, α e * a e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e he _ => mul_nonneg (ha e he) (hr e he))
    _ = ∑ f ∈ fs, β f * b f := heq
    _ ≤ ∑ f ∈ fs, β f * c :=
      Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hupper f hf) (hb f hf))
    _ = c := by rw [← Finset.sum_mul, hnorm, one_mul]

/-- Summing nonnegative projection tests over a finite cover gives a
unit-rate lower bound whenever one covering term has rate one. -/
theorem cover_contact_rate {I : Type*} (s : Finset I) (a : I → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {i : I} (hi : i ∈ s) (he : a i = 1) :
    1 ≤ ∑ j ∈ s, a j := by
  classical
  rw [← he]
  exact Finset.single_le_sum (fun j hj => ha j hj) hi

/-- A uniform strict projection-rate gap can dominate a tied second-order
offset by scaling the correction. -/
theorem cover_second_order {M γ a b h k : ℝ}
    (hM : 0 ≤ M) (ha : 1 ≤ a) (hb : b ≤ 1 - γ)
    (hgap : k-h < 2*M*γ) :
    k+2*M*b < h+2*M*a := by
  have hab : γ ≤ a-b := by linarith
  have hscale := mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2*M)
  nlinarith only [hscale, hgap]

end W57.ConvexProjection


/-! Arithmetic interfaces for STRESS-ODD-SET-MATCHING.md.
The graph decomposition, stress capacities, Tutte–Berge identity and
matching polytope theorem are inputs, not asserted in this module. -/
namespace W57.StressOddSet

open scoped BigOperators

/-- Sum componentwise stress bounds and the unit-path diameter bounds. -/
theorem component_budget {I : Type*} (s : Finset I) (w d k : I → ℝ)
    (hw : ∀ i ∈ s, w i ≤ d i)
    (hd : ∀ i ∈ s, d i ≤ k i - 1) :
    (∑ i ∈ s, w i) ≤ (∑ i ∈ s, k i) - (s.card : ℝ) := by
  classical
  calc
    (∑ i ∈ s, w i) ≤ ∑ i ∈ s, d i := Finset.sum_le_sum hw
    _ ≤ ∑ i ∈ s, (k i - 1) := Finset.sum_le_sum hd
    _ = (∑ i ∈ s, k i) - (s.card : ℝ) := by
      rw [Finset.sum_sub_distrib]
      simp

/-- Abstract geometric Tutte–Berge correction with summed diameter
deficits and the number of even components retained. -/
theorem tutte_geometric_correction {W z d m e δ : ℝ}
    (hcap : W ≤ 2*z+d) (htb : 2*m = 2*z+d+e+δ) :
    W+e+δ ≤ 2*m := by
  linarith

/-- Localization plus lossless matching rounding gives the outer bound. -/
theorem outer_matching {D p m : ℝ} (hD : 160 ≤ D)
    (hp : 1/2-1/D ≤ p) (hm : D*p/2 ≤ m) :
    (D-2)/4 ≤ m ∧ (79:ℝ)*D/320 ≤ m := by
  have hDp : 0 < D := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hp (le_of_lt hDp)
  have heq : D*(1/2-1/D) = D/2-1 := by
    field_simp [ne_of_gt hDp] <;> ring
  rw [heq] at hscaled
  constructor <;> linarith

end W57.StressOddSet


/-! Finite stress interfaces for STRESS-PROJECTED-CYCLE-PRUNING.md.
Graph condensation and the construction of its monotone potential are
inputs. The geometric root is not asserted. -/
namespace W57.ProjectedCycle

open scoped BigOperators

/-- A monotone potential with zero total weighted increase eliminates every
strictly increasing arc from the support of a nonnegative circulation. -/
theorem strict_arc_zero {I : Type*} (s : Finset I) (w a : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hz : ∑ i ∈ s, w i * a i = 0)
    {i : I} (hi : i ∈ s) (hpos : 0 < a i) : w i = 0 := by
  classical
  have hle : w i * a i ≤ ∑ j ∈ s, w j * a j :=
    Finset.single_le_sum (fun j hj => mul_nonneg (hw j hj) (ha j hj)) hi
  rw [hz] at hle
  by_contra hne
  have hp : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm hne)
  exact (not_lt_of_ge hle) (mul_pos hp hpos)

/-- A directed cycle balancing upward unit projections against downward
diameter projections uses at least D/c unit arcs if one descent is D. -/
theorem cycle_projection_budget {E F : Type*} (es : Finset E) (fs : Finset F)
    (a : E → ℝ) (b : F → ℝ) (D c : ℝ)
    (ha : ∀ e ∈ es, a e ≤ c) (hb : ∀ f ∈ fs, 0 ≤ b f)
    (heq : (∑ e ∈ es, a e) = ∑ f ∈ fs, b f)
    {f : F} (hf : f ∈ fs) (hD : b f = D) :
    D ≤ (es.card : ℝ) * c := by
  classical
  calc
    D = b f := hD.symm
    _ ≤ ∑ j ∈ fs, b j := Finset.single_le_sum (fun j hj => hb j hj) hf
    _ = ∑ e ∈ es, a e := heq.symm
    _ ≤ ∑ _e ∈ es, c := Finset.sum_le_sum ha
    _ = (es.card : ℝ) * c := by simp

/-- On a unit pair a weakly expanding linear velocity has a nonnegative
exact quadratic squared-length increment. -/
theorem weak_unit_motion {t a b : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ 1 + 2*t*a + t^2*b := by
  have h₁ : 0 ≤ 2*t*a := by positivity
  have h₂ : 0 ≤ t^2*b := by positivity
  linarith

end W57.ProjectedCycle


/-! Scalar interfaces for JOINT-STRESS-REFILL-COUNTERMODEL.md.
Periodic repetition, Thue's packing density bound, lattice counting,
and the ring geometry are external hypotheses, not proved here. -/
namespace W57.JointRefillCountermodel

/-- The rhombic covolume surplus is at most two thirds of the squared-gap
parameter, after normalization by the triangular covolume. -/
theorem rhombic_covolume_excess {h c eta : ℝ}
    (hc : 0 < c) (hc2 : c^2 = 3/4)
    (hh : h^2 = c^2 + eta - eta^2) :
    h/c - 1 ≤ 2*eta/3 := by
  have hp : 2*c*(h-c) ≤ eta := by
    nlinarith only [hh, sq_nonneg (h-c), sq_nonneg eta]
  have he : 2*c*(c*(2*eta/3)) = eta := by
    calc
      2*c*(c*(2*eta/3)) = (4/3*c^2)*eta := by ring
      _ = eta := by rw [hc2]; ring
  have hb : h-c ≤ c*(2*eta/3) := by
    by_contra! hbad
    have hs := mul_pos (show 0 < 2*c by positivity) (sub_pos.mpr hbad)
    nlinarith only [hs, he, hp]
  have hd : h/c ≤ 1+2*eta/3 := by
    apply (div_le_iff₀ hc).2
    nlinarith only [hb]
  linarith only [hd]

/-- An integer local cardinality gain is impossible under the periodic
density budget with period less than K and surplus at most 2/(3*K²). -/
theorem periodic_gain_nonpositive {g : ℤ} {m K e : ℝ}
    (hm : 0 ≤ m) (hmK : m < K) (hK : 0 < K)
    (he : e ≤ 2/(3*K^2)) (hg : (g : ℝ) ≤ m^2*e) :
    g ≤ 0 := by
  have hmsq : m^2 < K^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hmK) (show 0 < K+m by linarith)]
  have hs : m^2*e ≤ m^2*(2/(3*K^2)) :=
    mul_le_mul_of_nonneg_left he (sq_nonneg m)
  have hr : m^2*(2/(3*K^2)) < 1 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (show 0 < 3*K^2 by positivity)).2
    nlinarith only [hmsq, sq_nonneg K]
  have hcast : (g : ℝ) < 1 := lt_of_le_of_lt (hg.trans hs) hr
  have hi : g < (1 : ℤ) := by exact_mod_cast hcast
  omega

/-- The interior anchor count is strictly greater than one eighth of
the total-site upper bound, when the indicated cell estimates hold. -/
theorem disjoint_triangle_ratio {R C n t : ℝ}
    (hR : 150 ≤ R) (hC : 0 < C)
    (hn : n ≤ C*R^2)
    (ht : C*(3*R/4-4)^2/4 ≤ t) :
    n < 8*t := by
  have hgap : (18/25 : ℝ)*R < 3*R/4-4 := by linarith
  have hsum : 0 < (3*R/4-4)+(18/25 : ℝ)*R := by linarith
  have hsq : ((18/25 : ℝ)*R)^2 < (3*R/4-4)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hgap) hsum]
  have hs : R^2 < 2*(3*R/4-4)^2 := by
    nlinarith only [hsq, sq_nonneg R]
  have hh := mul_lt_mul_of_pos_left hs hC
  nlinarith only [hh, hn, ht]

end W57.JointRefillCountermodel


/-! Arithmetic interfaces for CONVEX-BOUNDARY-EXCESS-PERIODIC-CORE.md.
The convex collar, periodic counting and global packing comparison remain
external geometric arguments. -/
namespace W57.ConvexBoundaryExcess

/-- Lower bound for the shielding depth of a short boundary segment. -/
theorem clearance_depth {c r eta : ℝ}
    (hc : 3/4 ≤ c) (hc2 : c^2 = 3/4)
    (hr : 0 ≤ r) (hr2 : r^2 = 1-(1+eta)^2/4)
    (he : 0 ≤ eta) (he' : eta ≤ 1/4) :
    c-eta/2 ≤ r := by
  have hp : 0 ≤ eta*(c-1/2-eta/2) :=
    mul_nonneg he (by linarith)
  have hs : (c-eta/2)^2 ≤ r^2 := by
    nlinarith only [hp, hc2, hr2]
  by_contra! hbad
  have hp' := mul_pos (sub_pos.mpr hbad)
    (show 0 < c-eta/2+r by linarith)
  nlinarith only [hs, hp']

/-- Charging a long boundary segment to its excess over unit length. -/
theorem bad_segment_charge {eta l : ℝ}
    (hl : 1+eta ≤ l) :
    eta*l ≤ (1+eta)*(l-1) := by
  nlinarith only [hl]

/-- The linear shell term cancels against erosion of the core diameter.
The shielding depth bound is supplied as a hypothesis on d. -/
theorem shell_cancellation {c k D d a : ℝ}
    (hc2 : c^2 = 3/4) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hac : a ≤ 2*c) (hD : d ≤ D-a) :
    k*d^2 + 2*k*a*D ≤ k*D^2+3*k := by
  have hs : d^2 ≤ (D-a)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hD)
      (show 0 ≤ D-a+d by linarith)]
  have ht : a^2 ≤ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac)
      (show 0 ≤ 2*c+a by linarith), hc2]
  have h1 := mul_le_mul_of_nonneg_left hs hk
  have h2 := mul_le_mul_of_nonneg_left ht hk
  nlinarith only [h1, h2]

/-- Balance the bad-boundary cost at eta=sqrt(E/D), expressed
without a division or square root. -/
theorem balanced_excess {eta D B k : ℝ}
    (he : 0 < eta) (he' : eta ≤ 1/4) (hD : 0 ≤ D)
    (hk : k ≤ 1) (hB : eta*B ≤ (1+eta)*D*eta^2) :
    2*k*eta*D+6*B ≤ 10*D*eta := by
  have h1 : B ≤ (1+eta)*D*eta := by
    by_contra! hbad
    have hp := mul_pos he (sub_pos.mpr hbad)
    nlinarith only [hp, hB]
  have h2 : (1+eta)*D*eta ≤ (5/4)*D*eta := by
    have hp := mul_nonneg (show 0 ≤ 1/4-eta by linarith)
      (mul_nonneg hD (le_of_lt he))
    nlinarith only [hp]
  have h3 : k*eta*D ≤ eta*D := by
    have hp := mul_nonneg (show 0 ≤ 1-k by linarith)
      (mul_nonneg (le_of_lt he) hD)
    nlinarith only [hp]
  have h4 : 0 ≤ D*eta := mul_nonneg hD (le_of_lt he)
  nlinarith only [h1, h2, h3, h4]

end W57.ConvexBoundaryExcess


/-! Arithmetic interfaces for SHAPE-DEFICIT-PERIODIC-CORE-ISLANDS.md.
The Brunn-Minkowski, periodic counting and geometric hypotheses are
not proved in these scalar declarations. -/
namespace W57.ShapeDeficit

/-- The area deficit after erosion retains the indicated fraction,
in denominator-cleared form. R and a are the comparison radii. -/
theorem erosion_deficit_cross {R a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (haR : a ≤ R) :
    (R-2*t)*(R^2-a^2) ≤ R*((R-t)^2-(a-t)^2) := by
  have h := mul_nonneg (mul_nonneg ht ha) (sub_nonneg.mpr haR)
  nlinarith only [h]

/-- Retaining part of the actual area bound while spending the
remaining part on the cubic boundary correction. -/
theorem area_sensitive_mix {A C M delta theta : ℝ}
    (ht : 0 ≤ theta) (ht' : theta ≤ 1)
    (hA : A ≤ C) (hM : A ≤ M-delta) :
    A ≤ (1-theta)*C+theta*M-theta*delta := by
  have h1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht')
  have h2 := mul_le_mul_of_nonneg_left hM ht
  nlinarith only [h1,h2]

/-- The reference-density deficit remains a saving even when defect
islands contain arbitrary populations at the universal density. -/
theorem density_island_deficit {rho rhoStar V M : ℝ}
    (hr : rho ≤ rhoStar) (hV : V ≤ M) :
    rho*M+(rhoStar-rho)*V ≤ rhoStar*M := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hV)
  nlinarith only [h]

end W57.ShapeDeficit


/-! Scalar interfaces for SHARP-BOUNDARY-COLLAR-COUNT.md.
The geometric horizontal spacing and the reference-packing count
remain separate hypotheses. -/
namespace W57.SharpBoundaryCollar

/-- The endpoint-anchored spacing bound charges an escaping-site
count directly to length excess, without a rectangle-area factor. -/
theorem collar_excess_charge {eta l m : ℝ}
    (he : 0 ≤ eta) (he' : eta ≤ 1) (hl : 1+eta ≤ l)
    (hm : (1+eta)*(m+1) ≤ 2*l) :
    eta*m ≤ l-1 := by
  have h1 := mul_le_mul_of_nonneg_left hm he
  have h2 := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hl)
  have h3 : (1+eta)*(eta*m-(l-1)) ≤ 0 := by
    nlinarith only [h1,h2]
  by_contra! hbad
  have hp := mul_pos (show 0 < 1+eta by linarith) (sub_pos.mpr hbad)
  linarith only [hp,h3]

/-- Squared value of the optimized two-term shell cost, using
denominator-cleared balancing hypotheses. -/
theorem balanced_cost_square {k D E eta q : ℝ}
    (hq : q = 2*k*D*eta) (hE : E = q*eta) :
    (2*k*D*eta+q)^2 = 8*k*D*E := by
  rw [hq] at hE ⊢
  rw [hE]
  ring

/-- Exact rational lower bound for the new asymptotic excess floor. -/
theorem explicit_excess_floor :
    ((73 : ℝ)/10000)^2*(17/10)*(7/88) > 7/1000000 := by
  norm_num

end W57.SharpBoundaryCollar


/-! Scalar interfaces for BOUNDARY-GAP-CUBIC-CHARGE.md.
The geometric collar, periodic count and isoperimetric inequality are
external hypotheses. -/
namespace W57.BoundaryGapCharge

/-- Subtract the boundary excess from the collar count before
charging the long boundary segment. -/
theorem signed_collar_charge {eta l m : ℝ}
    (hm : (1+eta)*(m+1) ≤ 2*l) :
    (1+eta)*(m-(l-1)) ≤ (1-eta)*l := by
  nlinarith only [hm]

/-- The cubic shape charge has a uniform coefficient for D ≥ 160,
in denominator-cleared form. -/
theorem cubic_coefficient {D rho : ℝ}
    (hD : 160 ≤ D) (hrho : 1 ≤ rho) :
    D/28 ≤ (rho/2)*(D-4)*(11/144) := by
  have h := mul_nonneg (sub_nonneg.mpr hrho)
    (show 0 ≤ D-4 by linarith)
  nlinarith only [h, hD]

/-- The maximum net contribution of a long gap is at most
(9/4)*sqrt(D), expressed with s = sqrt(D) and cleared D. -/
theorem cubic_gap_cap {l s : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s) :
    l*s^2-l^3/28 ≤ (9/4)*s^3 := by
  by_cases h : l ≤ 9*s
  · have h1 := mul_nonneg (sq_nonneg (l-3*s))
      (show 0 ≤ l+6*s by linarith)
    have h2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg s)
    nlinarith only [h1,h2]
  · have h1 := mul_nonneg
      (mul_nonneg (show 0 ≤ l-9*s by linarith)
        (show 0 ≤ l+9*s by linarith)) hl
    have h2 := mul_nonneg hl (sq_nonneg s)
    have h3 : 0 ≤ s^3 := by positivity
    nlinarith only [h1,h2,h3]

/-- Rational strict margin for the disjoint boundary-edge floor. -/
theorem boundary_gap_ratio :
    (4/9 : ℝ)*(73/10000-2/1000) > 1/500 := by
  norm_num

end W57.BoundaryGapCharge


/-! Scalar interfaces for BOUNDARY-NORMAL-MEASURE-CUBIC-CHARGE.md.
The support-function measure, cutoff and geometric comparison are
hypotheses external to these arithmetic lemmas. -/
namespace W57.BoundaryNormalMeasure

/-- Bound the cutoff enlargement and the derivative-energy term.
Here s is sqrt(D), u is (j*D)^(2/3), c and w are the two errors. -/
theorem angular_error_cap {s u c w : ℝ}
    (hs : 40 ≤ s) (hu : 0 ≤ u)
    (hc : s*c ≤ (s+12)*u) (hw : w^2 ≤ 9*u^2) :
    c+w ≤ 5*u := by
  have hc' : c ≤ 2*u := by
    by_contra! hbad
    have h1 := mul_pos (show 0 < s by linarith) (sub_pos.mpr hbad)
    have h2 := mul_nonneg (show 0 ≤ s-12 by linarith) hu
    nlinarith only [h1,h2,hc]
  have hw' : w ≤ 3*u := by
    by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad)
      (show 0 < w+3*u by linarith)
    nlinarith only [hp,hw]
  linarith only [hc',hw']

/-- Positive cubic charge is dominated by the original segment length. -/
theorem positive_charge_le_length {l D : ℝ}
    (hl : 0 ≤ l) (hD : 0 < D) :
    max 0 (l-l^3/(28*D)) ≤ l := by
  have h : 0 ≤ l^3/(28*D) := by positivity
  exact max_le hl (by linarith)

/-- The signed cubic comparison and the angular capacity together
give a necessary lower bound on the covered angular-length budget. -/
theorem angular_charge_floor {n k D eta J S C M R a s u gamma : ℝ}
    (hn : 1+k*D^2+gamma*D ≤ n)
    (hupper : n ≤ k*D^2+2*k*eta*D+J+S)
    (hSC : S ≤ C) (hCM : C ≤ M+R)
    (hM : M ≤ (D/2+6*s)*a+5*u) :
    (gamma-2*k*eta)*D+1-J ≤ (D/2+6*s)*a+5*u+R := by
  nlinarith only [hn,hupper,hSC,hCM,hM]

end W57.BoundaryNormalMeasure


/-! Scalar interfaces for BOUNDARY-ANGULAR-QUANTIZATION.md.
The support distribution, Wirtinger and circle integration steps remain
written mathematical arguments, not consequences of this scalar section. -/
namespace W57.BoundaryAngularQuantization

/-- Exact cancellation for the mean-zero primitive in the norm estimate.
All norm symbols here stand for squared L2 norms, and inner is the cross term. -/
theorem primitive_norm_cancellation {prim centered deriv inner combined : ℝ}
    (hp : prim ≤ centered) (hc : 0 ≤ centered)
    (hi : inner = -centered)
    (hs : combined = prim+deriv+2*inner) :
    combined ≤ deriv := by
  linarith

/-- The normalized angular error has cube j^2 / D, not j^2 / D^2. -/
theorem normalized_angular_cube {u j D : ℝ}
    (hD : 0 < D) (hu : u^3 = (j*D)^2) :
    D*(u/D)^3 = j^2 := by
  field_simp
  nlinarith only [hu]

/-- Optimize the scalar tent inequality at r=c/(2*j).
The distance integral and analytic error are e and w. -/
theorem tent_quantization {c j r e w : ℝ}
    (hj : 0 < j) (hr : 2*j*r = c)
    (h : r*c-j*r^2/2 ≤ e+w) :
    3*c^2 ≤ 8*j*(e+w) := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 8*j by positivity)
  have h2 := congrArg (fun x : ℝ => x^2) hr
  have h3 := congrArg (fun x : ℝ => 4*c*x) hr
  nlinarith only [h1,h2,h3]

end W57.BoundaryAngularQuantization


/-! Scalar and finite-sum interfaces for DIAMETER-ANCHORED-ANGULAR-CAPACITY.md.
The support-function measure identity and geometric chord bounds are
explicit inputs, not theorems of this section. -/
namespace W57.DiameterAnchoredAngularCapacity

/-- A face of the difference body lies in the diameter disk.
The squared chord bound implies the claimed width deficit. -/
theorem atom_width_deficit {D w L : ℝ}
    (hD : 0 < D) (hL : L^2 ≤ 4*(D^2-w^2)) :
    L^2/(8*D) ≤ D-w := by
  apply (div_le_iff₀ (show 0 < 8*D by positivity)).2
  nlinarith only [hL, sq_nonneg (D-w)]

/-- Divide the central-difference mass bound by its positive
sine-kernel lower bound. The double-angle identity is explicit. -/
theorem local_window_capacity {D s c delta mass : ℝ}
    (hs : 0 < s) (hc : 1-c = 2*s^2)
    (h : s*mass ≤ 2*D*(1-c)+2*delta*c) :
    mass ≤ 4*D*s+2*delta*c/s := by
  have hm : mass ≤ (2*D*(1-c)+2*delta*c)/s :=
    (le_div_iff₀ hs).2 (by nlinarith only [h])
  have he : (2*D*(1-c)+2*delta*c)/s = 4*D*s+2*delta*c/s := by
    rw [hc]
    field_simp
    <;> ring
  linarith only [hm,he]

/-- The exact paired-gap budgets preserve the total width deficit. -/
theorem paired_gap_budget {ι : Type*} (S : Finset ι)
    (D : ℝ) (g mass deficit : ι → ℝ)
    (h : ∀ i ∈ S, mass i = D*g i-deficit i) :
    (∑ i ∈ S, mass i) = D*(∑ i ∈ S, g i)-(∑ i ∈ S, deficit i) := by
  calc
    (∑ i ∈ S, mass i) = ∑ i ∈ S, (D*g i-deficit i) :=
      Finset.sum_congr rfl h
    _ = D*(∑ i ∈ S, g i)-(∑ i ∈ S, deficit i) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]

end W57.DiameterAnchoredAngularCapacity


/-! Arithmetic interfaces for PAIRED-GAP-BOUNDARY-ARITHMETIC.md.
The geometric gap assignment, cycle matching, and angular pairing are
explicit inputs rather than kernel-verified geometry here. -/
namespace W57.PairedGapBoundaryArithmetic

theorem nonunit_tradeoff {D k s m : ℝ}
    (hk : D ≤ k) (hm : k-s-1 ≤ 2*m) :
    (D-s-1)/2 ≤ m := by
  linarith only [hk,hm]

theorem nonunit_branch {D k b m : ℝ}
    (hD : 160 ≤ D) (hk : D ≤ k)
    (hb : k/2 ≤ b) (hm : b-1 ≤ 2*m) :
    D/5 ≤ m := by
  linarith only [hD,hk,hb,hm]

theorem retained_pairs {D p b r : ℝ}
    (hD : 160 ≤ D) (hp : D/8-1 ≤ p)
    (hb : b ≤ D/16) (hr : p ≤ b+r) :
    D/20 ≤ r := by
  linarith only [hD,hp,hb,hr]

/-- A positive rational squared difference with numerator at least one
cannot have denominator below the quadratic scale. -/
theorem quadratic_denominator {D q x a : ℝ}
    (hD : 0 < D) (hq : 0 ≤ q)
    (hx : x*D^2 ≤ a^2) (hn : 1 ≤ q*x) :
    D^2 ≤ q*a^2 := by
  have h1 := mul_le_mul_of_nonneg_left hx hq
  have h2 := mul_le_mul_of_nonneg_right hn (sq_nonneg D)
  nlinarith only [h1,h2]

end W57.PairedGapBoundaryArithmetic


/-! Local arithmetic interfaces for LOCAL-BOUNDARY-TRIPLE-ARITHMETIC.md.
The geometric and Holder counting inputs are not formalized here. -/
namespace W57.LocalBoundaryTripleArithmetic

theorem local_triple_matching {D h bArea bLength good m : ℝ}
    (hh : D ≤ h) (ha : bArea ≤ D/2) (hl : bLength ≤ D/4)
    (hg : h ≤ bArea+bLength+good) (hm : good ≤ 5*m) :
    D/20 ≤ m := by
  linarith only [hh,ha,hl,hg,hm]

theorem clean_unit_triple_matching {D h bTurn bEdges good m : ℝ}
    (hh : D ≤ h) (ht : bTurn ≤ D/4) (he : bEdges ≤ D/4)
    (hg : h ≤ bTurn+2*bEdges+good) (hm : good ≤ 5*m) :
    D/20 ≤ m := by
  linarith only [hh,ht,he,hg,hm]

theorem positive_integer_square_lower {s : ℝ} {N : ℤ}
    (hs : 0 < s) (hN : (N : ℝ) = s^2) : 1 ≤ s := by
  have hposR : 0 < (N : ℝ) := by
    rw [hN]
    positivity
  have hpos : 0 < N := by exact_mod_cast hposR
  have hN1 : 1 ≤ N := by omega
  have hsq : (1 : ℝ) ≤ s^2 := by
    rw [← hN]
    exact_mod_cast hN1
  by_contra! hc
  have hp : 0 < (1-s)*(1+s) := mul_pos (sub_pos.mpr hc) (by linarith only [hs])
  nlinarith only [hp,hsq]

/-- The integer Gram determinant gives a linear denominator obstruction. -/
theorem local_common_denominator {D q T C : ℝ} {N : ℤ}
    (hD : 0 < D) (hq : 0 < q) (hT : 0 < T)
    (harea : T*D ≤ C) (hN : (N : ℝ) = (2*q*T)^2) :
    D ≤ 2*q*C := by
  have hlower : 1 ≤ 2*q*T :=
    positive_integer_square_lower (by positivity) hN
  have h1 := mul_le_mul_of_nonneg_right hlower (le_of_lt hD)
  have h2 := mul_le_mul_of_nonneg_left harea (show 0 ≤ 2*q by positivity)
  nlinarith only [h1,h2]

/-- A near-four squared site distance has the quadratic denominator obstruction. -/
theorem near_four_denominator {D q z a : ℝ} {N : ℤ}
    (hD : 0 < D) (hq : 0 < q) (hz : z < 4)
    (hgap : (4-z)*D^2 ≤ a^2)
    (hN : (N : ℝ) = q*(4-z)) :
    D^2 ≤ q*a^2 := by
  have hposR : 0 < (N : ℝ) := by
    rw [hN]
    exact mul_pos hq (sub_pos.mpr hz)
  have hpos : 0 < N := by exact_mod_cast hposR
  have hN1 : 1 ≤ N := by omega
  have h1 : (1 : ℝ) ≤ q*(4-z) := by
    rw [← hN]
    exact_mod_cast hN1
  exact W57.PairedGapBoundaryArithmetic.quadratic_denominator
    hD (le_of_lt hq) hgap h1

end W57.LocalBoundaryTripleArithmetic
