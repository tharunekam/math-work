import Mathlib

namespace Erdos132.OppositeLowerBoundary

def lb (p x y : ℝ) : ℝ := (x+p/2)^2+y^2
def rb (p x y : ℝ) : ℝ := (x-p/2)^2+y^2
def lt (q h x y : ℝ) : ℝ := (x+q/2)^2+(y-h)^2
def rt (q h x y : ℝ) : ℝ := (x-q/2)^2+(y-h)^2

/-- Squared-distance affine dependence of the four trapezoid anchors.
The two diameter fibers are (lb,rt) and (rb,lt). -/
theorem anchor_balance (p q h x y : ℝ) :
    q*lb p x y+p*rt q h x y=q*rb p x y+p*lt q h x y := by
  unfold lb rb lt rt
  ring

theorem bottom_difference (p x y : ℝ) :
    lb p x y-rb p x y=2*p*x := by
  unfold lb rb
  ring

theorem top_difference (q h x y : ℝ) :
    lt q h x y-rt q h x y=2*q*x := by
  unfold lt rt
  ring

/-- Mixed palette point gives a rational orbit ratio through positive
coefficients. No division by a possibly vanishing signed sum. -/
theorem mixed_palette_rational (p q a b c d : ℚ) (r : ℝ)
    (hpos : 0<q*c+p*d)
    (heq : ((q*a+p*b : ℚ) : ℝ)=r*((q*c+p*d : ℚ) : ℝ)) :
    r=(((q*a+p*b)/(q*c+p*d) : ℚ) : ℝ) := by
  have hn : (((q*c+p*d : ℚ) : ℝ))≠0 := by exact_mod_cast (ne_of_gt hpos)
  push_cast
  have heq' : (q : ℝ)*(a : ℝ)+(p : ℝ)*(b : ℝ)=
      r*((q : ℝ)*(c : ℝ)+(p : ℝ)*(d : ℝ)) := by push_cast at heq; exact heq
  have hn' : (q : ℝ)*(c : ℝ)+(p : ℝ)*(d : ℝ)≠0 := by
    push_cast at hn
    exact hn
  exact (eq_div_iff hn').mpr heq'.symm

/-- Opposite parity of the two base grades precludes equality between
nonzero powers-of-four differences. This is the valuation arithmetic
used to force a common-color point onto the symmetry axis. -/
theorem different_base_parity (p q u v : ℤ)
    (hbase : (p-q)%2=1) (hu : u%2=0) (hv : v%2=0) :
    q+u≠p+v := by omega

theorem axis_if_bottom_equal (p x y : ℝ) (hp : p≠0)
    (heq : lb p x y=rb p x y) : x=0 := by
  have h : 2*p*x=0 := by
    rw [← bottom_difference p x y,heq,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hp)

theorem axis_height_dot (p q h y : ℝ) :
    2*y*h=lb p 0 y-lt q h 0 y+h^2+(q^2-p^2)/4 := by
  unfold lb lt
  ring

/-- Two rational height-dot observations with a nonzero rational physical
separation would make h² a rational square. -/
theorem axis_separation_forces_square (y z h : ℝ) (u v t : ℚ)
    (hy : y*h=(u : ℝ)) (hz : z*h=(v : ℝ))
    (hd : (y-z)^2=(t : ℝ)^2) (ht : t≠0) :
    h^2=(((u-v)/t : ℚ) : ℝ)^2 := by
  have ht' : (t : ℝ)≠0 := by exact_mod_cast ht
  have hprod : (t : ℝ)^2*h^2=((u : ℝ)-(v : ℝ))^2 := by
    rw [← hd,← hy,← hz]
    ring
  push_cast
  field_simp [ht']
  <;> nlinarith [hprod]

/-- Scaled height numerator is 7 mod 8 for two even powers of two. -/
theorem height_mod_eight : ∀ A C : ZMod 8,
    (A=0 ∨ A=2 ∨ A=4 ∨ A=6) →
    (C=0 ∨ C=2 ∨ C=4 ∨ C=6) →
    4*A^2-(C-1)^2=7 := by decide

/-- A square with an odd denominator cannot represent the 7 mod 8 class. -/
theorem seven_not_odd_square : ∀ a b : ZMod 8,
    (b=1 ∨ b=3 ∨ b=5 ∨ b=7) → a^2≠7*b^2 := by decide

/-- If A²=7B² mod 8, A and B are both even. This is enough when a rational
square is written in reduced integer numerator and denominator. -/
theorem seven_square_even_pair : ∀ a b : ZMod 8,
    a^2=7*b^2 →
    (a=0 ∨ a=2 ∨ a=4 ∨ a=6) ∧
    (b=0 ∨ b=2 ∨ b=4 ∨ b=6) := by decide

/-- Full anisotropic F3 support after anchoring the two doubled fibers. -/
theorem bisector_line : ∀ x y : ZMod 3,
    x^2+y^2=(x-1)^2+y^2 ↔ x=2 := by decide

theorem bisector_pair_norm : ∀ y z : ZMod 3,
    y≠z → (y-z)^2=1 := by decide

theorem mixed_point : (0:ZMod 3)^2+1^2=1 ∧
    (0-1:ZMod 3)^2+1^2=2 := by decide

theorem boundary_removed (n occupied doubled : ℕ)
    (hn : n=occupied+doubled) (hocc : occupied≤9) (hd : doubled≤2)
    (hboundary : occupied=9 → doubled≠2) : n≤10 := by omega

end Erdos132.OppositeLowerBoundary
#print axioms Erdos132.OppositeLowerBoundary.anchor_balance
#print axioms Erdos132.OppositeLowerBoundary.bottom_difference
#print axioms Erdos132.OppositeLowerBoundary.top_difference
#print axioms Erdos132.OppositeLowerBoundary.mixed_palette_rational
#print axioms Erdos132.OppositeLowerBoundary.different_base_parity
#print axioms Erdos132.OppositeLowerBoundary.axis_if_bottom_equal
#print axioms Erdos132.OppositeLowerBoundary.axis_height_dot
#print axioms Erdos132.OppositeLowerBoundary.axis_separation_forces_square
#print axioms Erdos132.OppositeLowerBoundary.height_mod_eight
#print axioms Erdos132.OppositeLowerBoundary.seven_not_odd_square
#print axioms Erdos132.OppositeLowerBoundary.seven_square_even_pair
#print axioms Erdos132.OppositeLowerBoundary.bisector_line
#print axioms Erdos132.OppositeLowerBoundary.bisector_pair_norm
#print axioms Erdos132.OppositeLowerBoundary.mixed_point
#print axioms Erdos132.OppositeLowerBoundary.boundary_removed
