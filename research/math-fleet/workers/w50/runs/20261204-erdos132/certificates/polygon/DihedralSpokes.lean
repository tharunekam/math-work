import Mathlib

namespace Erdos132.DihedralSpokes
open scoped ComplexConjugate Classical

/-- Two complex points with the same ranges to zero and one coincide
or are reflected in the real axis. -/
theorem two_centres (a b : ℂ) (rad : ‖a‖=‖b‖) (chord : dist a 1=dist b 1) :
    a=b ∨ a=conj b := by
  have h₁ := congrArg (fun t : ℝ => t^2) rad
  have h₂ := congrArg (fun t : ℝ => t^2) chord
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero] at h₁ h₂
  have re : a.re=b.re := by nlinarith only [h₁,h₂]
  have im : (a.im-b.im)*(a.im+b.im)=0 := by
    rw [re] at h₁
    nlinarith only [h₁]
  rcases mul_eq_zero.mp im with pos|neg
  · exact Or.inl (Complex.ext re (sub_eq_zero.mp pos))
  · exact Or.inr (Complex.ext (by exact re) (by change a.im = -b.im; linarith only [neg]))

/-- For observers at equal radius, sharing one spoke label to vertices
of the same regular polygon forces a dihedral orbit relation. The
transferred multiplier is an actual mth root of unity. -/
theorem same_radius {m : ℕ} {p q x y : ℂ} (xnorm : ‖x‖=1) (ynorm : ‖y‖=1)
    (xroot : x^m=1) (yroot : y^m=1) (rad : ‖q‖=‖p‖) (spoke : dist q y=dist p x) :
    ∃z : ℂ,z^m=1 ∧ (q=z*p ∨ q=z*conj p) := by
  have nz (v : ℂ) (h : ‖v‖=1) : v≠0 := by
    intro eq
    rw [eq,norm_zero] at h
    exact zero_ne_one h
  have fixed (a b : ℂ) (h : ‖b‖=1) : dist (a/b) 1=dist a b := calc
    _=dist (a/b) (b/b) := by rw [div_self (nz _ h)]
    _=_ := by simp only [dist_eq_norm,←sub_div,norm_div,h,div_one]
  have moduli : ‖q/y‖=‖p/x‖ := by simp only [norm_div,xnorm,ynorm,div_one,rad]
  have lengths := (fixed q y ynorm).trans (spoke.trans (fixed p x xnorm).symm)
  rcases two_centres _ _ moduli lengths with direct|flipped
  · refine ⟨y/x,by rw [div_pow,xroot,yroot,div_one],Or.inl ?_⟩
    calc
      q=(q/y)*y := (div_mul_cancel₀ _ (nz _ ynorm)).symm
      _=(p/x)*y := by rw [direct]
      _=(y/x)*p := by ring
  · refine ⟨y/conj x,?_,Or.inr ?_⟩
    · rw [div_pow,yroot,←map_pow,xroot,map_one,div_one]
    · calc
        q=(q/y)*y := (div_mul_cancel₀ _ (nz _ ynorm)).symm
        _=conj (p/x)*y := by rw [flipped]
        _=(y/conj x)*conj p := by rw [map_div₀];ring

end Erdos132.DihedralSpokes
#print axioms Erdos132.DihedralSpokes.two_centres
#print axioms Erdos132.DihedralSpokes.same_radius
