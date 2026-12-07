import QuadraticSignRational
import SignedValuationDomination
import Mathlib.Analysis.Complex.Basic

namespace Erdos132.QuadraticSignPhysical
open QuadraticSignMap

noncomputable def radical (d : ℕ) : ℂ := ⟨0,Real.sqrt (d:ℝ)⟩
noncomputable def point (d : ℕ) (a b : ℚ) : ℂ := (a:ℂ)+(b:ℂ)*radical d
def form (d : ℕ) (a b : ℚ) : ℚ := a^2+(d:ℚ)*b^2

theorem root_square (d : ℕ) : (radical d)^2= -(d:ℂ) := by
  have sq := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  apply Complex.ext
  · simp [radical,pow_two,Complex.mul_re] at *
    all_goals linarith
  · simp [radical,pow_two,Complex.mul_im]

theorem root_independent (d : ℕ) (positive : 0<d) : Independent (radical d) := by
  intro a b h
  have re := congrArg Complex.re h
  have im := congrArg Complex.im h
  simp only [radical,Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,
    Complex.zero_re,mul_zero,zero_mul,sub_zero,add_zero] at re
  simp only [radical,Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    Complex.zero_im,mul_zero,zero_mul,zero_add,add_zero] at im
  have pos : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast positive)
  have b₀ : (b:ℝ)=0 := (mul_eq_zero.mp im).resolve_right pos.ne'
  exact ⟨by exact_mod_cast re,by exact_mod_cast b₀⟩

theorem point_sub (d : ℕ) (a b c e : ℚ) :
    point d a b-point d c e=point d (a-c) (b-e) := by
  unfold point; push_cast; ring

theorem point_mul (d : ℕ) (a b c e : ℚ) :
    point d a b*point d c e=point d (a*c-(d:ℚ)*b*e) (a*e+b*c) := by
  unfold point; push_cast
  linear_combination (b:ℂ)*(e:ℂ)*root_square d

theorem point_norm (d : ℕ) (a b : ℚ) :
    Complex.normSq (point d a b)=((form d a b:ℚ):ℝ) := by
  have sq := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  simp [point,radical,form,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  all_goals linear_combination (b:ℝ)^2*sq

/-- Inverting one nonzero displacement and multiplying by an equal-length
displacement stays in the rational quadratic chart, with rational norm
form exactly one. No integrality or sign hypotheses are supplied. -/
theorem quotient (d : ℕ) (a b c e : ℚ) (nz : point d c e≠0)
    (equal : ‖point d a b‖=‖point d c e‖) :
    ∃x y : ℚ,form d x y=1 ∧ point d x y*point d c e=point d a b := by
  have nonzero : form d c e≠0 := by
    intro zero
    have small := point_norm d c e
    rw [zero,Rat.cast_zero] at small
    exact nz (Complex.normSq_eq_zero.mp small)
  let x := (a*c+(d:ℚ)*b*e)/form d c e
  let y := (b*c-a*e)/form d c e
  have coord₁ : x*c-(d:ℚ)*y*e=a := by
    dsimp only [x,y]
    field_simp [nonzero]
    unfold form
    ring
  have coord₂ : x*e+y*c=b := by
    dsimp only [x,y]
    field_simp [nonzero]
    unfold form
    ring
  have link : point d x y*point d c e=point d a b := by rw [point_mul,coord₁,coord₂]
  have unit : ‖point d x y‖=1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr nz)
    rw [←norm_mul,link,one_mul,equal]
  have norm := (point_norm d x y).symm.trans (Complex.normSq_eq_norm_sq _)
  rw [unit,one_pow] at norm
  exact ⟨x,y,by exact_mod_cast norm,link⟩

/-- One signed Krull valuation works for every equal-length displacement
in an entire affine copy of the chosen imaginary quadratic plane. The
cardinality of the actual physical set is unrestricted. -/
theorem from_sites (d : ℕ) (positive : 0<d) (sf : Squarefree d) (S : Set ℂ)
    (o L : ℂ) (scale : L≠0)
    (coordinates : ∀z∈S,∃a b : ℚ,z=o+L*point d a b) :
    ∃V : ValuationSubring ℂ,∀a∈S,∀b∈S,∀x∈S,∀y∈S,
      b≠a→dist x y=dist a b→SignedKrullLevel.SignedRatio V.valuation (y-x) (b-a) := by
  obtain ⟨p,prime,A,φ,sign⟩ := QuadraticSignRational.chart_signs d sf (radical d)
    (root_square d) (root_independent d positive)
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨V,all⟩ := SignedValuationDomination.from_specialization A φ
  refine ⟨V,?_⟩
  intro a ha b hb x hx y hy distinct eq
  obtain ⟨a₁,a₂,ah⟩ := coordinates a ha
  obtain ⟨b₁,b₂,bh⟩ := coordinates b hb
  obtain ⟨x₁,x₂,xh⟩ := coordinates x hx
  obtain ⟨y₁,y₂,yh⟩ := coordinates y hy
  have d₁ : b-a=L*point d (b₁-a₁) (b₂-a₂) := by rw [ah,bh,←point_sub]; ring
  have d₂ : y-x=L*point d (y₁-x₁) (y₂-x₂) := by rw [xh,yh,←point_sub]; ring
  have nz : point d (b₁-a₁) (b₂-a₂)≠0 := by
    intro zero
    exact (sub_ne_zero.mpr distinct) (by rw [d₁,zero,mul_zero])
  have equal : ‖point d (y₁-x₁) (y₂-x₂)‖=‖point d (b₁-a₁) (b₂-a₂)‖ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr scale)
    rw [←norm_mul,←norm_mul,←d₁,←d₂,←dist_eq_norm,←dist_eq_norm]
    exact (dist_comm y x).trans (eq.trans (dist_comm a b))
  obtain ⟨r,s,unit,link⟩ := quotient d _ _ _ _ nz equal
  obtain ⟨z,ev,sgn⟩ := sign r s unit
  refine all _ _ ⟨z,?_,sgn⟩
  change (z:ℂ)=point d r s at ev
  rw [ev,d₁,d₂,←link]
  ring

end Erdos132.QuadraticSignPhysical
#print axioms Erdos132.QuadraticSignPhysical.root_independent
#print axioms Erdos132.QuadraticSignPhysical.quotient
#print axioms Erdos132.QuadraticSignPhysical.from_sites
