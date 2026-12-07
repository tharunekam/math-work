import ReflectionAnchorFrame

namespace Erdos132.FrozenTripleAlgebra
open Erdos132.PlanarGram
open Erdos132.ReflectionStarRare (flip)

def horizontal (r : ℝ) : Plane := !₂[r,0]

private theorem ext2 {p q : Plane} (h₁ : p 0=q 0) (h₂ : p 1=q 1) : p=q := by
  ext i
  fin_cases i
  · exact h₁
  · exact h₂

theorem flip_flip (p : Plane) : flip (flip p)=p := by
  apply ext2 rfl
  change -(-(p 1))=p 1
  ring

theorem flip_horizontal (r : ℝ) : flip (horizontal r)=horizontal r := by
  apply ext2 rfl
  change -(0:ℝ)=0
  simp

theorem flip_zero : flip (0:Plane)=0 := by
  apply ext2 rfl
  change -(0:ℝ)=0
  simp

theorem flip_sq (p q : Plane) : sqDist (flip p) (flip q)=sqDist p q := by
  rw [sqDist_coords,sqDist_coords]
  change (p 0-q 0)^2+(-p 1-(-q 1))^2=(p 0-q 0)^2+(p 1-q 1)^2
  ring

/-- If distinct fixed anchors at abscissas 0,r,s have their three squared
ranges to p multiplied by h, then h=1. -/
theorem line_scale (p q : Plane) {r s h : ℝ} (r0 : r≠0) (s0 : s≠0) (rs : r≠s)
    (zero : sqDist (0:Plane) q=h*sqDist 0 p)
    (one : sqDist (horizontal r) q=h*sqDist (horizontal r) p)
    (two : sqDist (horizontal s) q=h*sqDist (horizontal s) p) : h=1 := by
  simp only [sqDist_coords] at zero one two
  change (0-q 0)^2+(0-q 1)^2=h*((0-p 0)^2+(0-p 1)^2) at zero
  change (r-q 0)^2+(0-q 1)^2=h*((r-p 0)^2+(0-p 1)^2) at one
  change (s-q 0)^2+(0-q 1)^2=h*((s-p 0)^2+(0-p 1)^2) at two
  have A : r*((1-h)*r-2*(q 0-h*p 0))=0 := by linear_combination one-zero
  have B : s*((1-h)*s-2*(q 0-h*p 0))=0 := by linear_combination two-zero
  have ar := (mul_eq_zero.mp A).resolve_left r0
  have bs := (mul_eq_zero.mp B).resolve_left s0
  have prod : (h-1)*(r-s)=0 := by linear_combination bs-ar
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr rs))

/-- Two sites with the same squared-distance scale s into a fixed noncollinear
anchor triple have their mutual squared distance multiplied by s². -/
theorem compare (p q P Q c : Plane) {r s : ℝ} (r0 : r≠0) (cy : c 1≠0)
    (p₀ : sqDist 0 P=s*sqDist 0 p) (q₀ : sqDist 0 Q=s*sqDist 0 q)
    (p₁ : sqDist (horizontal r) P=s*sqDist (horizontal r) p)
    (q₁ : sqDist (horizontal r) Q=s*sqDist (horizontal r) q)
    (p₂ : sqDist c P=s*sqDist c p) (q₂ : sqDist c Q=s*sqDist c q) :
    sqDist P Q=s^2*sqDist p q := by
  simp only [sqDist_coords] at p₀ q₀ p₁ q₁ p₂ q₂ ⊢
  change (0-P 0)^2+(0-P 1)^2=s*((0-p 0)^2+(0-p 1)^2) at p₀
  change (0-Q 0)^2+(0-Q 1)^2=s*((0-q 0)^2+(0-q 1)^2) at q₀
  change (r-P 0)^2+(0-P 1)^2=s*((r-p 0)^2+(0-p 1)^2) at p₁
  change (r-Q 0)^2+(0-Q 1)^2=s*((r-q 0)^2+(0-q 1)^2) at q₁
  have xraw : (2*r)*((P 0-Q 0)-s*(p 0-q 0))=0 := by linear_combination p₀-q₀-p₁+q₁
  have xx := sub_eq_zero.mp ((mul_eq_zero.mp xraw).resolve_left (mul_ne_zero (by norm_num) r0))
  have yraw : (2*c 1)*((P 1-Q 1)-s*(p 1-q 1))=0 := by
    linear_combination p₀-q₀-p₂+q₂-2*c 0*xx
  have yy := sub_eq_zero.mp ((mul_eq_zero.mp yraw).resolve_left (mul_ne_zero (by norm_num) cy))
  rw [xx,yy]
  ring

end Erdos132.FrozenTripleAlgebra
#print axioms Erdos132.FrozenTripleAlgebra.line_scale
#print axioms Erdos132.FrozenTripleAlgebra.compare
