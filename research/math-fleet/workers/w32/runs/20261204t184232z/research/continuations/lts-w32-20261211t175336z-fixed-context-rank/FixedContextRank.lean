import Mathlib

namespace Fleet661

theorem fixedContextRank_circle_expansion (a b x y R : ℝ) :
    (x-a)^2+(y-b)^2=R ↔ x^2+y^2-2*(a*x+b*y)=R-a^2-b^2 := by
  constructor <;> intro h <;> nlinarith only [h]

theorem fixedContextRank_cancel_norm (a b x y : ℝ)
    (hn : x^2+y^2 ≠ 0)
    (hr : x^2+y^2=a*x+b*y) (hi : b*x=a*y) :
    x=a ∧ y=b := by
  have h₁ : x*(x-a)+y*(y-b)=0 := by nlinarith only [hr]
  have h₂ : x*(y-b)-y*(x-a)=0 := by nlinarith only [hi]
  have hx : (x^2+y^2)*(x-a)=0 := by
    linear_combination x*h₁-y*h₂
  have hy : (x^2+y^2)*(y-b)=0 := by
    linear_combination y*h₁+x*h₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)⟩

theorem fixedContextRank_first_diagonal (m e : ℕ)
    (hm : 0<m) (he : e<2*m) :
    ∃ k l : ℕ, k<m ∧ l≤m ∧ e+k=m-1+l := by
  by_cases h : e≤m-1
  · exact ⟨m-1-e,0,by omega,by omega,by omega⟩
  · exact ⟨0,e-(m-1),by omega,by omega,by omega⟩

theorem fixedContextRank_second_diagonal (m e : ℕ)
    (hm : 0<m) (he : e<2*m) :
    ∃ k l : ℕ, k≤m ∧ l<m ∧ e+k=m+l := by
  by_cases h : e≤m
  · exact ⟨m-e,0,by omega,by omega,by omega⟩
  · exact ⟨0,e-m,by omega,by omega,by omega⟩

end Fleet661
