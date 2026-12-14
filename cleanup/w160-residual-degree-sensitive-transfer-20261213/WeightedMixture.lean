import CopositiveTriple

namespace W160DegreeTransfer
open scoped BigOperators

/-- A nonnegative weighted slack implies that at least one energy is small.
Neither candidate has to meet the bound uniformly on the parameter region. -/
theorem weighted_energy_select (L E F a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (h : 0 ≤ a*(L-E)+b*(L-F)) : E ≤ L ∨ F ≤ L := by
  by_contra! hn
  rcases hn with ⟨he, hf⟩
  by_cases hapos : 0 < a
  · have h1 := mul_neg_of_pos_of_neg hapos (sub_neg.mpr he)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hf.le)
    linarith
  · have hbpos : 0 < b := by linarith
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr he.le)
    have h2 := mul_neg_of_pos_of_neg hbpos (sub_neg.mpr hf)
    linarith

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

/-- Two feasible candidates and a weighted energy certificate give a sparse half. -/
theorem weighted_sparse_half (w u v : V → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ w i)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ w i)
    (hm : (∑ i, u i) = 1/2) (hn : (∑ i, v i) = 1/2)
    (h : 0 ≤ a*(1/25-B R u u)+b*(1/25-B R v v)) :
    ∃ z : V → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ w i) ∧
      (∑ i, z i) = 1/2 ∧ B R z z ≤ 1/25 := by
  rcases weighted_energy_select (1/25) (B R u u) (B R v v) a b ha hb hab h with he | hf
  · exact ⟨u, hu, hm, he⟩
  · exact ⟨v, hv, hn, hf⟩

/-- Weighted triangle certificate, expressed via the signed slack identity.
This separates the bilinear expansion from the exact Schur test. -/
theorem weighted_triple_select (L E F a b A D G p q r x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (hA : 0 < A) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hD : 0 ≤ A*D-p^2) (hG : 0 ≤ A*G-q^2)
    (hr : A*r+p*q ≤ 0 ∨ (A*r+p*q)^2 ≤ (A*D-p^2)*(A*G-q^2))
    (hidentity : a*(L-E)+b*(L-F) =
      A*x^2 + D*y^2 + G*z^2 - 2*p*x*y - 2*q*x*z - 2*r*y*z) :
    E ≤ L ∨ F ≤ L := by
  apply weighted_energy_select L E F a b ha hb hab
  rw [hidentity]
  exact triple_slack_of_schur A D G p q r x y z hA hy hz hD hG hr

end W160DegreeTransfer
