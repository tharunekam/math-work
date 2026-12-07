import RankFourSharpBase
import RankFourSharpKernel
import RankFourSharpSeparator

noncomputable section

open scoped BigOperators

namespace WastlundRankFourSharpData

open WastlundRankFourSharpBase WastlundRankFourSharpKernel WastlundRankFourSeparator

abbrev Pair := Fin 7 × Fin 7
abbrev Index := Pair × Fin 7

def entry (p : Index) (l : Fin 7) : ℤ :=
  ∑ k : Fin 7, base p.1.1 p.1.2 k * d k p.2 l

def A (p : Index) : ℤ := entry p 0
def B (p : Index) : ℤ := entry p 1
def C (p : Index) (l : Fin 5) : ℤ := entry p ⟨l.val + 2, by omega⟩

/- All inequalities are kernel decisions on explicitly calculated integer dot
products. The square rows are excepted only from individual endpoint positivity. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 32000 in
theorem numeric : ∀ p : Index, (p.1 ≠ (0,0) → 0 < A p) ∧
    2*(∑ l : Fin 5, |C p l|) < A p + 2*B p := by decide

def row (p : Index) (w : ℂ) : ℂ := shape (A p : ℝ) (B p : ℝ) (fun l => (C p l : ℝ)) w

private theorem lin (w : ℂ) (v a b : Fin 7 → ℂ) (c : Fin 7 → Fin 5 → ℂ) :
    (∑ k, v k*a k) + (1-w)*((∑ k, v k*b k) +
      ∑ l : Fin 5, (∑ k, v k*c k l)*w^(l.val+1)) =
    ∑ k, v k*(a k+(1-w)*(b k+∑ l : Fin 5, c k l*w^(l.val+1))) := by
  have h : (∑ l : Fin 5, (∑ k, v k*c k l)*w^(l.val+1)) =
      ∑ k, v k*(∑ l : Fin 5, c k l*w^(l.val+1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h]
  calc
    _ = ∑ k, (v k*a k + (1-w)*(v k*b k + v k*(∑ l : Fin 5, c k l*w^(l.val+1)))) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by apply Finset.sum_congr rfl; intro k _; ring

theorem row_eq (p : Pair) (s : Fin 7) (w : ℂ) :
    row (p,s) w = ∑ k : Fin 7, (base p.1 p.2 k : ℂ)*spectral k s w := by
  unfold row shape A B C entry spectral
  push_cast
  exact lin w _ _ _ _

theorem column_eq (p : Pair) (t w : ℂ) :
    column p ((430+431*t)*(1+2*w)) (1600*(1+t)*(2+w)) =
      ∑ s : Fin 7, t^s.val * row (p,s) w := by
  unfold column
  calc
    _ = ∑ k : Fin 7, ∑ s : Fin 7, t^s.val*((base p.1 p.2 k : ℂ)*spectral k s w) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_assoc, transform, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [row_eq, Finset.mul_sum]

def power (p : Index) (X Y t : ℝ) : ℝ := X^p.1.1.val * Y^p.1.2.val * t^p.2.val

def family (X Y t : ℝ) (w : ℂ) : ℂ := ∑ p : Index, (power p X Y t : ℂ) * row p w

theorem family_eq (X Y t : ℝ) (w : ℂ) :
    expanded (X:ℂ) (Y:ℂ) ((430+431*(t:ℂ))*(1+2*w)) (1600*(1+(t:ℂ))*(2+w)) =
      family X Y t w := by
  unfold expanded family
  simp_rw [column_eq]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, power, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

end WastlundRankFourSharpData
