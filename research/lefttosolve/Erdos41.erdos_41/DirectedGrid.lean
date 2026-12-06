module

prelude
public import DriftGrid

@[expose] public section
namespace Erdos41.DirectedGrid
open Finset DriftGrid
open scoped BigOperators

private theorem walk (f : ℕ→ℝ) (δ : ℝ) (a h : ℕ)
    (step : ∀k<h,f (a+k+1)-f (a+k)≤δ) : f (a+h)≤f a+(h:ℝ)*δ := by
  induction h with
  | zero => simp
  | succ h ih =>
    have first := ih (fun k hk => step k (by omega))
    have last := step h (by omega)
    rw [show a+(h+1)=a+h+1 by omega,Nat.cast_succ]
    linarith

/-- Upper bounds for edge increments bound the increment between any two
coordinatewise ordered vertices within the square. -/
theorem path (F : ℕ→ℕ→ℝ) (n : ℕ) (δ : ℝ) (pos : 0≤δ)
    (step : ∀q∈square (n+1),dx F q≤δ ∧ dy F q≤δ)
    (a b i j : ℕ) (ai : a≤i) (bj : b≤j) (ix : i≤n) (jy : j≤n) :
    F i j≤F a b+2*(n:ℝ)*δ := by
  have x := walk (fun x => F x b) δ a (i-a) (by
    intro k hk
    exact (step (a+k,b) (mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)).1)
  have y := walk (F i) δ b (j-b) (by
    intro k hk
    exact (step (i,b+k) (mem_product.mpr
      ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)).2)
  rw [show a+(i-a)=i by omega] at x
  rw [show b+(j-b)=j by omega] at y
  have range : (i-a)+(j-b)≤2*n := by omega
  have r : ((i-a:ℕ):ℝ)+((j-b:ℕ):ℝ)≤2*(n:ℝ) := by exact_mod_cast range
  linarith [mul_le_mul_of_nonneg_right r pos]

theorem reverse_path (F : ℕ→ℕ→ℝ) (n : ℕ) (δ : ℝ) (pos : 0≤δ)
    (step : ∀q∈square (n+1),-(dx F q)≤δ ∧ -(dy F q)≤δ)
    (a b i j : ℕ) (ai : a≤i) (bj : b≤j) (ix : i≤n) (jy : j≤n) :
    F a b≤F i j+2*(n:ℝ)*δ := by
  let G (i j : ℕ) := -(F i j)
  have S (q : ℕ×ℕ) (hq : q∈square (n+1)) : dx G q≤δ ∧ dy G q≤δ := by
    obtain ⟨x,y⟩ := step q hq
    dsimp only [G,dx,dy] at *
    constructor <;> linarith
  have p := path G n δ pos S a b i j ai bj ix jy
  dsimp only [G] at p
  linarith

theorem small_rise (F : ℕ→ℕ→ℝ) (n : ℕ) (δ : ℝ) (p : 0≤δ)
    (h : ∀q∈square (n+1),dx F q≤δ ∧ dy F q≤δ) :
    (∑q∈square n,rise F q)≤2*(n:ℝ)^2*δ := by
  have term (q : ℕ×ℕ) (hq : q∈square n) : rise F q≤δ+δ := by
    obtain ⟨i,j⟩ := mem_product.mp hq
    obtain ⟨x,y⟩ := h q (mem_product.mpr
      ⟨mem_range.mpr ((mem_range.mp i).trans (Nat.lt_succ_self _)),
        mem_range.mpr ((mem_range.mp j).trans (Nat.lt_succ_self _))⟩)
    exact add_le_add (max_le x p) (max_le y p)
  calc
    _ ≤ ∑_q∈square n,(δ+δ) := sum_le_sum term
    _ = _ := by simp [square]; ring

theorem small_fall (F : ℕ→ℕ→ℝ) (n : ℕ) (δ : ℝ) (p : 0≤δ)
    (h : ∀q∈square (n+1),-(dx F q)≤δ ∧ -(dy F q)≤δ) :
    (∑q∈square n,fall F q)≤2*(n:ℝ)^2*δ := by
  have term (q : ℕ×ℕ) (hq : q∈square n) : fall F q≤δ+δ := by
    obtain ⟨i,j⟩ := mem_product.mp hq
    obtain ⟨x,y⟩ := h q (mem_product.mpr
      ⟨mem_range.mpr ((mem_range.mp i).trans (Nat.lt_succ_self _)),
        mem_range.mpr ((mem_range.mp j).trans (Nat.lt_succ_self _))⟩)
    exact add_le_add (max_le x p) (max_le y p)
  calc
    _ ≤ ∑_q∈square n,(δ+δ) := sum_le_sum term
    _ = _ := by simp [square]; ring

end Erdos41.DirectedGrid
#print axioms Erdos41.DirectedGrid.path
#print axioms Erdos41.DirectedGrid.reverse_path
#print axioms Erdos41.DirectedGrid.small_rise
#print axioms Erdos41.DirectedGrid.small_fall
