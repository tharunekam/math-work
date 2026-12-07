import QuadraticOddValue
import Mathlib.Analysis.Complex.Basic

open scoped ComplexConjugate
namespace Erdos132.QuadraticOddPhysical
variable {F G : Type*} [Field F] [LinearOrderedCommGroupWithZero G]

def z (ι : F →+* ℂ) (w : ℂ) (a b : F) : ℂ := ι a+ι b*w

theorem sub (ι : F →+* ℂ) (w : ℂ) (a b c e : F) :
    z ι w a b-z ι w c e=z ι w (a-c) (b-e) := by simp only [z,map_sub]; ring

theorem mul (ι : F →+* ℂ) (w : ℂ) (h : F) (root : w^2= -(ι h)) (a b c e : F) :
    z ι w a b*z ι w c e=z ι w (a*c-h*b*e) (a*e+b*c) := by
  simp only [z,map_add,map_sub,map_mul]
  linear_combination (ι b)*(ι e)*root

theorem norm (ι : F →+* ℂ) (real : ∀a,conj (ι a)=ι a) (w : ℂ) (imag : conj w= -w)
    (h : F) (root : w^2= -(ι h)) (a b : F) :
    ((Complex.normSq (z ι w a b):ℝ):ℂ)=ι (a^2+h*b^2) := by
  simp only [Complex.normSq_eq_conj_mul_self,z,map_add,map_mul,map_pow,real,imag]
  linear_combination -(ι b)^2*root

theorem quotient (ι : F →+* ℂ) (real : ∀a,conj (ι a)=ι a) (w : ℂ) (imag : conj w= -w)
    (h : F) (root : w^2= -(ι h)) (a b c e : F) (nz : z ι w c e≠0)
    (equal : ‖z ι w a b‖=‖z ι w c e‖) :
    ∃r s : F,r^2+h*s^2=1 ∧ z ι w r s*z ι w c e=z ι w a b := by
  let D := c^2+h*e^2
  have denominator : D≠0 := by
    intro zero
    have n := norm ι real w imag h root c e
    change ((Complex.normSq (z ι w c e):ℝ):ℂ)=ι D at n
    rw [zero,map_zero] at n
    exact nz (Complex.normSq_eq_zero.mp (Complex.ofReal_eq_zero.mp n))
  let r := (a*c+h*b*e)/D
  let s := (b*c-a*e)/D
  have eq₁ : r*c-h*s*e=a := by
    dsimp only [r,s]
    field_simp [denominator]
    dsimp only [D]
    ring
  have eq₂ : r*e+s*c=b := by
    dsimp only [r,s]
    field_simp [denominator]
    dsimp only [D]
    ring
  have eq : z ι w r s*z ι w c e=z ι w a b := by rw [mul ι w h root,eq₁,eq₂]
  have u : ‖z ι w r s‖=1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr nz)
    rw [←norm_mul,eq,one_mul,equal]
  refine ⟨r,s,?_,eq⟩
  apply ι.injective
  rw [←norm ι real w imag h root r s,Complex.normSq_eq_norm_sq,u,one_pow,Complex.ofReal_one,map_one]

/-- Physical consequence of the odd valuation criterion. The real metric
field can have arbitrary transcendence degree. Only the actual base
value square class of h matters. -/
theorem signed (v : Valuation F G) (ι : F →+* ℂ) (real : ∀a,conj (ι a)=ι a)
    (h : F) (odd : ∀r : F,v (h*r^2)≠1) (w : ℂ) (root : w^2= -(ι h)) (imag : conj w= -w)
    (S : Set ℂ) (o T : ℂ) (scale : T≠0)
    (coordinates : ∀x∈S,∃a b : F,x=o+T*z ι w a b) :
    ∃W : ValuationSubring ℂ,∀a∈S,∀b∈S,∀x∈S,∀y∈S,
      b≠a→dist x y=dist a b→SignedKrullLevel.SignedRatio W.valuation (y-x) (b-a) := by
  obtain ⟨W,rotate⟩ := QuadraticOddValue.rotations v ι h odd w root
  refine ⟨W,?_⟩
  intro a ha b hb x hx y hy sep eq
  obtain ⟨a₁,a₂,ea⟩ := coordinates a ha
  obtain ⟨b₁,b₂,eb⟩ := coordinates b hb
  obtain ⟨x₁,x₂,ex⟩ := coordinates x hx
  obtain ⟨y₁,y₂,ey⟩ := coordinates y hy
  have one : b-a=T*z ι w (b₁-a₁) (b₂-a₂) := by rw [ea,eb,←sub]; ring
  have two : y-x=T*z ι w (y₁-x₁) (y₂-x₂) := by rw [ex,ey,←sub]; ring
  have nz : z ι w (b₁-a₁) (b₂-a₂)≠0 := by
    intro zero
    exact sub_ne_zero.mpr sep (by rw [one,zero,mul_zero])
  have equal : ‖z ι w (y₁-x₁) (y₂-x₂)‖=‖z ι w (b₁-a₁) (b₂-a₂)‖ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr scale)
    rw [←norm_mul,←norm_mul,←one,←two,←dist_eq_norm,←dist_eq_norm]
    exact (dist_comm y x).trans (eq.trans (dist_comm a b))
  obtain ⟨r,s,unit,link⟩ := quotient ι real w imag h root _ _ _ _ nz equal
  obtain ⟨rot,ev,sgn⟩ := rotate r s unit
  refine ⟨rot,?_,sgn⟩
  change (rot:ℂ)=z ι w r s at ev
  rw [one,two,ev,←link]
  ring

end Erdos132.QuadraticOddPhysical
#print axioms Erdos132.QuadraticOddPhysical.norm
#print axioms Erdos132.QuadraticOddPhysical.quotient
#print axioms Erdos132.QuadraticOddPhysical.signed
