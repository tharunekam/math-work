import OrbitRectangle

namespace E138Regularity.Higher

open Finset
open scoped BigOperators ComplexConjugate

/-- Each coordinate equality has probability exactly 1/|G|. Thus the
weighted corner average has a nondegenerate witness above any threshold
whose margin exceeds the two equality probabilities. -/
theorem distinct_rectangle_of_average {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (R : (G × G) → G → G → ℝ) (cap : ∀ p x x', R p x x' ≤ 1)
    (b : ℝ) (hb : 0 ≤ b)
    (signal : b + 2/(Fintype.card G : ℝ) <
      𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G, R p x x') :
    ∃ (p : G × G) (x x' : G), p.1 ≠ p.2 ∧ x ≠ x' ∧ b < R p x x' := by
  classical
  by_contra none
  let I (x y : G) : ℝ := if x=y then 1 else 0
  have diag (x : G) : (𝔼 y : G, I x y) = 1/(Fintype.card G : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [I]
  have pairDiag : (𝔼 p : G × G, I p.1 p.2) = 1/(Fintype.card G : ℝ) := by
    simp only [← univ_product_univ, Finset.expect_product, diag, Fintype.expect_const]
  have each (p : G × G) (x x' : G) : R p x x' ≤ b + I x x' + I p.1 p.2 := by
    by_cases h₁ : x=x'
    · by_cases h₂ : p.1=p.2 <;> simp only [I,h₁,h₂,if_true,if_false,add_zero] <;>
        linarith [cap p x x']
    · by_cases h₂ : p.1=p.2
      · simp only [I,h₁,h₂,if_true,if_false,add_zero]
        linarith [cap p x x']
      · simp only [I,h₁,h₂,if_false,add_zero]
        exact le_of_not_gt (fun h => none ⟨p,x,x',h₂,h₁,h⟩)
  have ub : (𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G, R p x x') ≤
      𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G, b + I x x' + I p.1 p.2 :=
    expect_le_expect (fun p _ => expect_le_expect (fun x _ =>
      expect_le_expect (fun x' _ => each p x x')))
  simp only [expect_add_distrib, Fintype.expect_const, diag, pairDiag] at ub
  linarith

/-- In an additive group the two opposite-edge equalities each cost a
further 1/|G|. The remaining rectangles have four pairwise distinct shifts. -/
theorem four_distinct_shifts_of_average {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (R : (G × G) → G → G → ℝ) (cap : ∀ p x x', R p x x' ≤ 1)
    (b : ℝ) (hb : 0 ≤ b)
    (signal : b + 4/(Fintype.card G : ℝ) <
      𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G, R p x x') :
    ∃ (p : G × G) (x x' : G),
      [p.1-x,p.2-x,p.1-x',p.2-x'].Nodup ∧ b < R p x x' := by
  classical
  by_contra none
  let I (x y : G) : ℝ := if x=y then 1 else 0
  have diag (x : G) : (𝔼 y : G, I x y) = 1/(Fintype.card G : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [I]
  have pairDiag : (𝔼 p : G × G, I p.1 p.2) = 1/(Fintype.card G : ℝ) := by
    simp only [← univ_product_univ, Finset.expect_product, diag, Fintype.expect_const]
  have each (p : G × G) (x x' : G) :
      R p x x' ≤ b + I x x' + I p.1 p.2 + I (x + (p.2-p.1)) x' + I (x + (p.1-p.2)) x' := by
    have nonneg (u v : G) : 0 ≤ I u v := by dsimp [I]; split <;> norm_num
    have upper := cap p x x'
    have nn₁ := nonneg x x'
    have nn₂ := nonneg p.1 p.2
    have nn₃ := nonneg (x+(p.2-p.1)) x'
    have nn₄ := nonneg (x+(p.1-p.2)) x'
    by_cases h₁ : x=x'
    · have one : I x x'=1 := if_pos h₁
      linarith
    by_cases h₂ : p.1=p.2
    · have one : I p.1 p.2=1 := if_pos h₂
      linarith
    by_cases h₃ : x+(p.2-p.1)=x'
    · have one : I (x+(p.2-p.1)) x'=1 := if_pos h₃
      linarith
    by_cases h₄ : x+(p.1-p.2)=x'
    · have one : I (x+(p.1-p.2)) x'=1 := if_pos h₄
      linarith
    have d₁ : p.1-x ≠ p.2-x' := by
      intro h
      apply h₃
      calc
        _ = p.2-(p.1-x) := by abel
        _ = _ := by rw [h]; abel
    have d₂ : p.2-x ≠ p.1-x' := by
      intro h
      apply h₄
      calc
        _ = p.1-(p.2-x) := by abel
        _ = _ := by rw [h]; abel
    have distinct : [p.1-x,p.2-x,p.1-x',p.2-x'].Nodup := by
      simp [List.nodup_cons,h₁,h₂,d₁,d₂]
    simp only [I,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,add_zero]
    exact le_of_not_gt (fun h => none ⟨p,x,x',distinct,h⟩)
  have ub : (𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G, R p x x') ≤
      𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G,
        b + I x x' + I p.1 p.2 + I (x+(p.2-p.1)) x' + I (x+(p.1-p.2)) x' :=
    expect_le_expect (fun p _ => expect_le_expect (fun x _ =>
      expect_le_expect (fun x' _ => each p x x')))
  simp only [expect_add_distrib, Fintype.expect_const, diag, pairDiag] at ub
  linarith

/-- The pointwise corner weight is at most one for bounded complex edge tests. -/
theorem rectangle_value_cap {X Y : Type*} (A : X → Y → ℂ)
    (hA : ∀ x y, ‖A x y‖ ≤ 1) (p : Y × Y) (x x' : X) :
    (A x p.1 * conj (A x p.2) * conj (A x' p.1) * A x' p.2).re ≤ 1 := by
  apply (Complex.re_le_norm _).trans
  simp only [norm_mul, Complex.norm_conj]
  have product {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) (h0 : 0 ≤ s) : r*s ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hr hs h0 zero_le_one
  exact product (product (product (hA _ _) (hA _ _) (norm_nonneg _)) (hA _ _)
    (norm_nonneg _)) (hA _ _) (norm_nonneg _)

end E138Regularity.Higher
