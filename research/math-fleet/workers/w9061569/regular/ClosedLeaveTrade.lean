import Mathlib
open scoped BigOperators
namespace Erdos552

theorem closed_leave_trade_point (a b c k r s : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : a + c = k + r) (h2 : b + c = k + s) :
    a ≤ a*b+r := by
  by_cases hb0 : b = 0
  · subst b
    simp only [mul_zero, zero_add]
    omega
  · have hb1 : 1 ≤ b := by omega
    have hm := mul_nonneg ha (sub_nonneg.mpr hb1)
    nlinarith

theorem closed_leave_trade_sum {ι : Type*} [Fintype ι]
    (a b c r s : ι → ℤ) (k M : ℤ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (h1 : ∀ i, a i+c i=k+r i) (h2 : ∀ i, b i+c i=k+s i)
    (hc : (∑ i, a i*b i) ≤ M) :
    (∑ i, a i) ≤ M+∑ i, r i := by
  calc
    _ ≤ ∑ i, (a i*b i+r i) := Finset.sum_le_sum
      (fun i _ => closed_leave_trade_point (a i) (b i) (c i) k (r i) (s i)
        (ha i) (hb i) (hr i) (hs i) (h1 i) (h2 i))
    _ = (∑ i, a i*b i)+∑ i, r i := Finset.sum_add_distrib
    _ ≤ _ := add_le_add_right hc _

theorem closed_leave_trade_cross {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (U : ι → α → ℤ) (V : ι → β → ℤ)
    (h : ∀ x y, (∑ z, U z x * V z y) ≤ 1) :
    (∑ z, (∑ x, U z x)*(∑ y, V z y)) ≤
      (Fintype.card α : ℤ)*(Fintype.card β : ℤ) := by
  calc
    _ = ∑ z, ∑ x, ∑ y, U z x * V z y := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ x, ∑ z, ∑ y, U z x * V z y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ z, U z x * V z y := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ ≤ ∑ x : α, ∑ y : β, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.sum_le_sum (fun y _ => h x y)
    _ = _ := by simp

theorem closed_leave_trade_bad_columns (a b r s m e : ℝ)
    (h : r*(a-s) ≤ m) (h' : m ≤ a*b+e) :
    r*a ≤ a*b+(e+r*s) := by
  nlinarith

theorem closed_leave_trade_dichotomy (a b r δ E F : ℝ)
    (hd : 0 < δ) (hr : 2*δ ≤ r)
    (he : E ≤ δ^2) (hf : F ≤ δ^2)
    (h1 : r*a ≤ a*b+E) (h2 : r*b ≤ a*b+F) :
    (a < δ ∧ b < δ) ∨ (r-δ ≤ a ∧ r-δ ≤ b) := by
  have aux (x y e : ℝ) (hx : δ ≤ x) (he' : e ≤ δ^2)
      (h : r*x ≤ x*y+e) : r-δ ≤ y := by
    by_contra hn
    have hy : 0 < r-δ-y := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le hd hx
    have hm := mul_pos hx0 hy
    have hm2 := mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hx)
    nlinarith
  have h2' : r*b ≤ b*a+F := by simpa only [mul_comm b a] using h2
  by_cases hA : δ ≤ a
  · have hB := aux a b E hA he h1
    have hA' := aux b a F (by linarith) hf h2'
    exact Or.inr ⟨hA',hB⟩
  · by_cases hB : δ ≤ b
    · have hA' := aux b a F hB hf h2'
      have hB' := aux a b E (by linarith) he h1
      exact Or.inr ⟨hA',hB'⟩
    · exact Or.inl ⟨lt_of_not_ge hA,lt_of_not_ge hB⟩

theorem closed_leave_trade_transitive (x y z δ r : ℝ)
    (hx : x < 2*δ) (hy : y < 2*δ) (ht : z ≤ x+y)
    (hr : 3*δ < r) (hz : z < 2*δ ∨ 2*(r-δ) ≤ z) :
    z < 2*δ := by
  rcases hz with h | h
  · exact h
  · linarith

end Erdos552

#print axioms Erdos552.closed_leave_trade_point
#print axioms Erdos552.closed_leave_trade_sum
#print axioms Erdos552.closed_leave_trade_cross
#print axioms Erdos552.closed_leave_trade_bad_columns
#print axioms Erdos552.closed_leave_trade_dichotomy
#print axioms Erdos552.closed_leave_trade_transitive
