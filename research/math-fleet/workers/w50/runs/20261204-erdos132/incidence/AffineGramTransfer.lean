import IrrationalAspect

namespace Erdos132.AffineGramTransfer

open GaussianDyadic (Site)

def det (x y : Site) : ℤ := x.1*y.2-x.2*y.1

def transform (u v z : Site) : Site := (det z v, det u z)

def diff (x y : Site) : Site := (x.1-y.1,x.2-y.2)

def sum (x y : Site) : Site := (x.1+y.1,x.2+y.2)

noncomputable def quad (a b c : ℝ) (z : Site) : ℝ :=
  a*(z.1:ℝ)^2 + b*z.1*z.2 + c*(z.2:ℝ)^2

noncomputable def twiceInner (a b c : ℝ) (u v : Site) : ℝ :=
  2*a*u.1*v.1+b*(u.1*v.2+u.2*v.1)+2*c*u.2*v.2

theorem change_basis (a b c : ℝ) (u v z : Site) :
    (det u v : ℝ)^2 * quad a b c z =
      quad a b c u * (det z v : ℝ)^2 +
      twiceInner a b c u v * (det z v : ℝ) * (det u z : ℝ) +
      quad a b c v * (det u z : ℝ)^2 := by
  simp only [det,quad,twiceInner,Int.cast_sub,Int.cast_mul,Int.cast_add]
  ring

theorem polarize (a b c : ℝ) (x y : Site) :
    twiceInner a b c (sum x y) (diff x y) = 2*(quad a b c x-quad a b c y) := by
  simp only [sum,diff,quad,twiceInner,Int.cast_sub,Int.cast_add,Int.cast_mul]
  ring

theorem diagonal_det (x y : Site) : det (sum x y) (diff x y) = -2 * det x y := by
  simp only [sum,diff,det]
  ring

theorem transport_diff (u v x y : Site) :
    transform u v (diff x y) = diff (transform u v x) (transform u v y) := by
  apply Prod.ext <;> simp [transform,diff,det] <;> ring

theorem collinear_norm_product (a b c : ℝ) (x y : Site) (hdet : det x y=0) :
    quad a b c x * ((y.1:ℝ)^2+(y.2:ℝ)^2) =
      quad a b c y * ((x.1:ℝ)^2+(x.2:ℝ)^2) := by
  have h : (det x y : ℝ)=0 := by exact_mod_cast hdet
  have factor : quad a b c x * ((y.1:ℝ)^2+(y.2:ℝ)^2) -
      quad a b c y * ((x.1:ℝ)^2+(x.2:ℝ)^2) =
      (det x y : ℝ) * ((a-c)*(x.1*y.2+x.2*y.1)+b*(x.2*y.2-x.1*y.1)) := by
    simp only [quad,det,Int.cast_sub,Int.cast_mul,Int.cast_add]
    ring
  rw [h,zero_mul] at factor
  exact sub_eq_zero.mp factor

theorem transformed_form (r : ℝ) (u v x y : Site) :
    IrrationalAspect.form r (transform u v x) (transform u v y) =
      (det (diff x y) v : ℝ)^2 + r*(det u (diff x y) : ℝ)^2 := by
  simp only [IrrationalAspect.form,IrrationalAspect.firstSquare,IrrationalAspect.secondSquare,
    transform,diff,det,Int.cast_sub,Int.cast_pow,Int.cast_mul]
  ring

/-- The Gram coefficients fail to share one positive scale with rational
coefficients exactly when the quadratic form has no rational scaling
on the integer lattice. Testing the two basis vectors and their sum suffices. -/
def noncommensurate (a b c : ℝ) : Prop :=
  ¬ ∃ t : ℝ, 0 < t ∧ ∀ z : Site, ∃ q : ℚ, (q : ℝ)=t*quad a b c z

theorem scale_and_ratio (a b c : ℝ) (u v : Site) (det_ne : det u v ≠ 0)
    (orth : twiceInner a b c u v=0) (pos : 0 < quad a b c u)
    (nonrat : noncommensurate a b c) :
    Irrational (quad a b c v / quad a b c u) ∧
    0 < (det u v : ℝ)^2 / quad a b c u ∧
    ∀ z, ((det u v : ℝ)^2 / quad a b c u) * quad a b c z =
      ((det z v : ℝ)^2 + (quad a b c v / quad a b c u)*(det u z : ℝ)^2) := by
  have hpos : 0 < (det u v : ℝ)^2 / quad a b c u :=
    div_pos (sq_pos_of_ne_zero (by exact_mod_cast det_ne)) pos
  have ident (z : Site) : ((det u v : ℝ)^2 / quad a b c u) * quad a b c z =
      (det z v : ℝ)^2 + (quad a b c v / quad a b c u)*(det u z : ℝ)^2 := by
    have he := change_basis a b c u v z
    rw [orth,zero_mul,zero_mul,add_zero] at he
    field_simp [pos.ne']
    nlinarith only [he]
  refine ⟨?_,hpos,ident⟩
  rintro ⟨q,hq⟩
  apply nonrat
  refine ⟨_,hpos,fun z => ⟨((det z v : ℚ)^2 + q*(det u z : ℚ)^2),?_⟩⟩
  push_cast
  rw [ident,hq]

end Erdos132.AffineGramTransfer

#print axioms Erdos132.AffineGramTransfer.scale_and_ratio
