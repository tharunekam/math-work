module
prelude
public import RationalNormRefinement
public import GeneralRadialCharge

@[expose] public section
namespace Erdos41.GeometricRadialCoefficients
open RationalNormRefinement RefinedEllipticScalar

private theorem accuracy_pos (j : Nat) : 0<accuracy j := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 0<(2*accuracy j-1)^2
    exact Nat.pow_pos (by omega)

private theorem denominator_positive (a b : Nat) (bp : 0<b) (j : Nat) :
    0<(iterate a b j).denominator := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    change 0<b*(iterate a b j).denominator^2+a*(iterate a b j).numerator^2
    have keep : 0<b*(iterate a b j).denominator^2 := Nat.mul_pos bp (Nat.pow_pos ih)
    omega

private theorem numerator_ge (a b : Nat) (ab : a≤b) (ba : b≤2*a) (j : Nat) :
    (iterate a b j).denominator≤(iterate a b j).numerator := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    let g := iterate a b j
    obtain ⟨err,_⟩ := valid_at a b ab ba j
    change a*g.numerator^2+g.error=b*g.denominator^2 at err
    change g.denominator≤g.numerator at ih
    change b*g.denominator^2+a*g.numerator^2≤2*b*g.numerator*g.denominator
    calc
      _ ≤ 2*(b*g.denominator^2) := by omega
      _ = (2*b*g.denominator)*g.denominator := by grind
      _ ≤ (2*b*g.denominator)*g.numerator := Nat.mul_le_mul_left _ ih
      _ = _ := by grind

def direction (u v j D : Nat) : Nat × Nat :=
  let g := iterate (u^2+v^2) (2*v^2) j
  (D*u*g.numerator/(v*g.denominator),D*v*g.numerator/(v*g.denominator))

/-- The actual rational integer coefficient pair, for every denominator
and refinement count. Squared signal, disk and floors are all in Nat. -/
theorem angle (u v j D E : Nat) (uv : u≤v) (vp : 0<v) (dp : 2≤D)
    (retained : accuracy j*E^2≤(accuracy j-1)*(D-2)^2) :
    let c := direction u v j D
    c.1^2+c.2^2≤2*D^2 ∧ 2*E^2*(u^2+v^2)≤(c.1*u+c.2*v)^2 := by
  let a := u^2+v^2
  let b := 2*v^2
  let g := iterate a b j
  have squ := Nat.pow_le_pow_left uv 2
  have ab : a≤b := by dsimp only [a,b]; omega
  have ba : b≤2*a := by dsimp only [a,b]; omega
  have bp : 0<b := Nat.mul_pos (by decide) (Nat.pow_pos vp)
  have yp := denominator_positive a b bp j
  have yx := numerator_ge a b ab ba j
  change 0<g.denominator at yp
  change g.denominator≤g.numerator at yx
  have valid := valid_at a b ab ba j
  obtain ⟨eq,err⟩ := valid
  change a*g.numerator^2+g.error=b*g.denominator^2 at eq
  change accuracy j*g.error≤b*g.denominator^2 at err
  let w := v*g.denominator
  have wp : 0<w := Nat.mul_pos vp yp
  have scale : b*g.denominator^2=2*w^2 := by dsimp only [b,w]; grind
  rw [scale] at eq err
  have cap : a*g.numerator^2≤2*w^2 := by omega
  have kpos := accuracy_pos j
  have times := congrArg (fun z => accuracy j*z) eq
  change accuracy j*(a*g.numerator^2+g.error)=accuracy j*(2*w^2) at times
  rw [Nat.mul_add] at times
  have diff : (accuracy j-1)*(2*w^2)+2*w^2=accuracy j*(2*w^2) := by
    have hk : accuracy j-1+1=accuracy j := Nat.sub_add_cancel (by omega)
    calc
      _ = (accuracy j-1+1)*(2*w^2) := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [hk]
  have rad : 2*(accuracy j-1)*w^2≤accuracy j*(a*g.numerator^2) := by
    rw [show 2*(accuracy j-1)*w^2=(accuracy j-1)*(2*w^2) by grind]
    omega
  have loss : (u+v)*w≤2*(a*g.numerator) := calc
    (u+v)*w ≤ (2*v)*w := Nat.mul_le_mul_right _ (by omega)
    _ = (2*v^2)*g.denominator := by dsimp only [w]; grind
    _ ≤ (2*a)*g.numerator := Nat.mul_le_mul ba yx
    _ = 2*(a*g.numerator) := Nat.mul_assoc _ _ _
  exact GeneralRadialCharge.bound u v w g.numerator D E (accuracy j) wp kpos dp
    (by simpa only [Nat.mul_comm (accuracy j-1) ((D-2)^2)] using retained) cap rad loss

theorem fine (u v : Nat) (uv : u≤v) (vp : 0<v) :
    let c := direction u v 5 radius
    c.1^2+c.2^2≤2*radius^2 ∧ 2*kept^2*(u^2+v^2)≤(c.1*u+c.2*v)^2 :=
  angle u v 5 radius kept uv vp (by decide) rounding

end Erdos41.GeometricRadialCoefficients
#print axioms Erdos41.GeometricRadialCoefficients.angle
#print axioms Erdos41.GeometricRadialCoefficients.fine
