import Init
namespace SixInputs.PositiveDoubles

/-- A rational square represented with a positive denominator has integral root
whenever its value is integral. -/
theorem cancel_square (e d n : Nat) (hd : 0 < d) (H : e^2 = d^2*n) :
    ∃ y : Nat, y^2=n := by
  let g := d.gcd e
  let k := d/g
  let t := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have dd : k*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have ee : t*g=e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have h1 : g^2*t^2 = g^2*(k^2*n) := by
    calc
      g^2*t^2 = (t*g)^2 := by grind
      _ = e^2 := by rw [ee]
      _ = d^2*n := H
      _ = (k*g)^2*n := by rw [dd]
      _ = g^2*(k^2*n) := by grind
  have gpos : 0<g^2 := by have := Nat.mul_pos hg hg; grind
  have h2 := Nat.eq_of_mul_eq_mul_left gpos h1
  have kd : k∣t^2 := ⟨k*n, by grind⟩
  have cop : k.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have k1 := (cop.pow_right 2).eq_one_of_dvd kd
  exact ⟨t,by simpa [k1] using h2⟩

def coeff₂ (b u : Int) := -b^2*u^2+b*u^3+2*b*u^2-b*u-1
def coeff₁ (b u : Int) := b^2*u^3+2*b^2*u^2-b^2*u+3*b*u^2+8*b*u+b+2
def coeff₀ (b : Int) := -(b-1)^2

theorem quadratic_at_unit (b c u : Int) :
    (u-1)*(b*c)*((1+u)*(1+b*u)*(1+c*u)) -
      ((b*c)^2*u^4-2*(b*c)*(1+b+c)*u^2-8*(b*c)*u+(1+b+c)^2-4*(b+c+b*c)) =
      coeff₂ b u*c^2+coeff₁ b u*c+coeff₀ b := by
  unfold coeff₂ coeff₁ coeff₀
  grind

theorem square_discriminant (b c u v : Int) (h : u=4*v+1)
    (eqn : coeff₂ b u*c^2+coeff₁ b u*c+coeff₀ b=0) :
    (2*coeff₂ b u*c+coeff₁ b u)^2 =
      (4*(u+1)*(b*u+1))^2 * (b*(v+1)*(b*v+1)) := by
  have h1 : (2*coeff₂ b u*c+coeff₁ b u)^2 =
      (coeff₁ b u)^2-4*coeff₂ b u*coeff₀ b := by
    have H := congrArg (fun z : Int => 4*coeff₂ b u*z) eqn
    grind
  rw [h1]
  subst u
  unfold coeff₂ coeff₁ coeff₀
  grind

theorem final_factors (c u : Int) :
    coeff₂ (u+3) u*c^2+coeff₁ (u+3) u*c+coeff₀ (u+3) =
      ((u+2)^2-c)*(c*(u^3+4*u^2+3*u+1)-1) := by
  unfold coeff₂ coeff₁ coeff₀
  grind

#print axioms cancel_square
#print axioms quadratic_at_unit
#print axioms square_discriminant
#print axioms final_factors
end SixInputs.PositiveDoubles
