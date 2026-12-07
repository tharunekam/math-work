import Mathlib

namespace E138Regularity.Higher

def bilinearFrequency {R:Type*} [CommRing R] (A B C D y z:R) : R :=
  A*y*z+B*y+C*z+D

/-- Three nested progressions preserve all corner, slope, and mixed terms of
a transverse bilinear character. The one multiplier q₁q₂q₃ is physical. -/
theorem nested_bilinear_frequency {R:Type*} [CommRing R]
    (A B C D a b q r s u v i j:R) :
    q*r*s*bilinearFrequency A B C D (a+q*u+q*r*i) (b+q*v+q*r*j) =
      q*r*s*bilinearFrequency A B C D (a+q*u) (b+q*v)+
      (s*i)*(q^2*r^2*(A*b+B))+(s*j)*(q^2*r^2*(A*a+C))+
      (s*(r^2*(i*v+j*u)+r^3*i*j))*(q^3*A) := by
  unfold bilinearFrequency
  ring

/-- Approximation errors from previous scales retain their correct integer
multiplicities after both transverse origins change. -/
theorem nested_bilinear_frequency_error (A B C D a b:ℝ)
    (q r s u v i j:ℕ) (z₀ z₁ z₂ z₃:ℤ) (ε₀ ε₁ ε₂:ℝ)
    (base:|((q*r*s:ℕ):ℝ)*bilinearFrequency A B C D (a+q*u) (b+q*v)-z₀|≤ε₀)
    (slope₁:|(q:ℝ)^2*(r:ℝ)^2*(A*b+B)-z₁|≤ε₁)
    (slope₂:|(q:ℝ)^2*(r:ℝ)^2*(A*a+C)-z₂|≤ε₁)
    (top:|(q:ℝ)^3*A-z₃|≤ε₂) :
    ∃ z:ℤ,|((q*r*s:ℕ):ℝ)*bilinearFrequency A B C D
        (a+q*u+((q*r*i:ℕ):ℝ)) (b+q*v+((q*r*j:ℕ):ℝ))-z|≤
      ε₀+(((s*i+s*j:ℕ):ℝ))*ε₁+
        (((s*(r^2*(i*v+j*u)+r^3*i*j):ℕ):ℝ))*ε₂ := by
  let w₁:=s*i
  let w₂:=s*j
  let w₃:=s*(r^2*(i*v+j*u)+r^3*i*j)
  let L:=((q*r*s:ℕ):ℝ)*bilinearFrequency A B C D (a+q*u) (b+q*v)
  let F:=(q:ℝ)^2*(r:ℝ)^2*(A*b+B)
  let G:=(q:ℝ)^2*(r:ℝ)^2*(A*a+C)
  let T:=(q:ℝ)^3*A
  refine ⟨z₀+(w₁:ℤ)*z₁+(w₂:ℤ)*z₂+(w₃:ℤ)*z₃,?_⟩
  have decomp:((q*r*s:ℕ):ℝ)*bilinearFrequency A B C D
        (a+q*u+((q*r*i:ℕ):ℝ)) (b+q*v+((q*r*j:ℕ):ℝ))-
        ((z₀+(w₁:ℤ)*z₁+(w₂:ℤ)*z₂+(w₃:ℤ)*z₃:ℤ):ℝ)=
      ((L-(z₀:ℝ))+(w₁:ℝ)*(F-(z₁:ℝ)))+(w₂:ℝ)*(G-(z₂:ℝ))+(w₃:ℝ)*(T-(z₃:ℝ)) := by
    dsimp [L,F,G,T,w₁,w₂,w₃,bilinearFrequency]
    push_cast
    ring
  have bounded (w:ℕ) (x e:ℝ) (h:|x|≤e) : |(w:ℝ)*x|≤(w:ℝ)*e := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg w)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w)
  have h₁:=bounded w₁ _ _ slope₁
  have h₂:=bounded w₂ _ _ slope₂
  have h₃:=bounded w₃ _ _ top
  rw [decomp]
  calc
    _ ≤ |((L-(z₀:ℝ))+(w₁:ℝ)*(F-(z₁:ℝ)))+(w₂:ℝ)*(G-(z₂:ℝ))|+|(w₃:ℝ)*(T-(z₃:ℝ))| := abs_add_le _ _
    _ ≤ (|(L-(z₀:ℝ))+(w₁:ℝ)*(F-(z₁:ℝ))|+|(w₂:ℝ)*(G-(z₂:ℝ))|)+|(w₃:ℝ)*(T-(z₃:ℝ))| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((|L-(z₀:ℝ)|+|(w₁:ℝ)*(F-(z₁:ℝ))|)+|(w₂:ℝ)*(G-(z₂:ℝ))|)+|(w₃:ℝ)*(T-(z₃:ℝ))| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ε₀+(w₁:ℝ)*ε₁+(w₂:ℝ)*ε₁+(w₃:ℝ)*ε₂ := by
      exact add_le_add (add_le_add (add_le_add base h₁) h₂) h₃
    _ = _ := by simp only [w₁,w₂,w₃,Nat.cast_add];ring

end E138Regularity.Higher
