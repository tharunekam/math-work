module

prelude
public import Init.Grind

@[expose] public section
namespace Erdos41.QuarticFiveObstruction
open Lean.Grind

variable {K : Type} [CommRing K]

/-- The degree-two and degree-three coordinates after multiplying the
quartic relation by its root uniquely determine the middle coefficients. -/
theorem middle (a b c : K) (h₃ : a^2+b=0) (h₂ : a*b+c=0) : b=-(a^2) ∧ c=a^3 := by
  have hb : b=-(a^2) := by grind only
  rw [hb] at h₂
  exact ⟨hb,by grind only⟩

theorem fifth (u z : K) (h₄ : u^4=u^3-u^2+u+z) : u^5=(1+z)*u+z := by
  calc
    _ = u^4*u := by grind only
    _ = (u^3-u^2+u+z)*u := by rw [h₄]
    _ = u^4-u^3+u^2+z*u := by grind only
    _ = _ := by rw [h₄]; grind only

/-- This identity makes the normalized projective step a cube in
characteristic two. -/
theorem cube (h₂ : (2:K)=0) (u z : K) (h₄ : u^4=u^3-u^2+u+z) : u*(u+1)^3=z := by
  have eq : u*(u+1)^3=(u^4-u^3+u^2-u)+2*(2*u^3+u^2+u) := by grind only
  rw [eq,h₄,h₂]
  grind only

def affine (a b x : K) := b+a*x

/-- The q-Frobenius of an F4-affine line has no four-cycle when it
acts linearly on the F4 coordinate. -/
theorem orbit (h₂ : (2:K)=0) (a b x : K) (ha : a=1 ∨ a^2+a+1=0) :
    affine a b (affine a b x)=x ∨
    affine a b (affine a b (affine a b x))=x := by
  rcases ha with ha|ha
  · left
    subst a
    have eq : affine 1 b (affine 1 b x)=x+2*b := by unfold affine; grind only
    rw [eq,h₂]
    grind only
  · right
    have slope : a^3=(a-1)*(a^2+a+1)+1 := by grind only
    rw [ha] at slope
    have power : a^3=1 := by grind only
    have eq : affine a b (affine a b (affine a b x))=(a^2+a+1)*b+a^3*x := by
      unfold affine
      grind only
    rw [eq,ha,power]
    grind only

end Erdos41.QuarticFiveObstruction
#print axioms Erdos41.QuarticFiveObstruction.middle
#print axioms Erdos41.QuarticFiveObstruction.fifth
#print axioms Erdos41.QuarticFiveObstruction.cube
#print axioms Erdos41.QuarticFiveObstruction.orbit
