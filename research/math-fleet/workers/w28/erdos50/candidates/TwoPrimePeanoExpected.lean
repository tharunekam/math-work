import Mathlib

def W28Expected : Prop :=
  (∀ x R p : ℝ, 0<x → x<R → R/(R-x)<p →
    0<R*(1-1/p)-x ∧ R*(1-1/p)/(R*(1-1/p)-x) =
      R/(R-x)+(R/(R-x))*(R/(R-x)-1)/(p-R/(R-x))) ∧
  (∀ (F : ℝ → ℝ) (x : ℝ) (A : Set ℝ),
    (∀ M : ℝ, 0<M → ∀ δ : ℝ, 0<δ →
      ∃ r u v : ℝ, 0<r ∧ r≤1 ∧ r≤δ ∧ u∈A ∧ v∈A ∧ |u-x|≤r ∧ |v-x|≤r ∧
        M*(|v-u|+r^2)<|F v-F u|) →
    ¬ ∃ b c : ℝ, ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ t∈A, |t-x|≤δ →
      |F t-(F x+b*(t-x)+c*(t-x)^2)| ≤ ε*|t-x|^2)
