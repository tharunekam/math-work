import FormalConjectures.ErdosProblems.«661»

open scoped BigOperators

namespace Fleet661ScopedAffine

/-- Omission of one row in the normalized zero-sum constraint loses no information. -/
theorem rowCompletion {ι : Type*} (s : Finset ι) (u v l : ι → ℚ)
    (j : ι) (hj : j ∈ s) (hl : l j ≠ 0)
    (hu : ∑ i ∈ s, u i / l i = 0)
    (hv : ∑ i ∈ s, v i / l i = 0)
    (he : ∀ i ∈ s, i ≠ j → u i = v i) :
    u j = v j := by
  classical
  have hrest : (∑ i ∈ s.erase j, u i / l i) =
      ∑ i ∈ s.erase j, v i / l i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1]
  have hsu := Finset.sum_erase_add s (fun i => u i / l i) hj
  have hsv := Finset.sum_erase_add s (fun i => v i / l i) hj
  have hdiv : u j / l j = v j / l j := by
    linarith only [hu, hv, hsu, hsv, hrest]
  calc
    u j = (u j / l j) * l j := (div_mul_cancel₀ _ hl).symm
    _ = (v j / l j) * l j := by rw [hdiv]
    _ = v j := div_mul_cancel₀ _ hl

/-- Fixed local norms leave exactly the bilinear part of the two-row squared norm. -/
theorem twoRowNormDelta (a b x y u v x' y' u' v' : ℤ)
    (h₁ : x^2+y^2=x'^2+y'^2) (h₂ : u^2+v^2=u'^2+v'^2) :
    (a*x+b*u)^2+(a*y+b*v)^2-((a*x'+b*u')^2+(a*y'+b*v')^2) =
      2*a*b*(x*u+y*v-(x'*u'+y'*v')) := by
  calc
    _ = a^2*(x^2+y^2-(x'^2+y'^2)) + b^2*(u^2+v^2-(u'^2+v'^2)) +
        2*a*b*(x*u+y*v-(x'*u'+y'*v')) := by ring
    _ = _ := by rw [h₁, h₂]; ring

end Fleet661ScopedAffine

