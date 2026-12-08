import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace A154258.Elliptic

def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve.Affine R :=
  ⟨0,0,0,a,b⟩

/-- Division-free affine conditions. Each allowed denominator comes with a multiplicative inverse. -/
def ValidAdd {R : Type*} [CommRing R] (a x y u v s w X Y : R) : Prop :=
  ((x=u ∧ y=v ∧ (2*y)*w=1 ∧ s*(2*y)=3*x^2+a) ∨
    ((x-u)*w=1 ∧ s*(x-u)=y-v)) ∧
  X=s^2-x-u ∧ Y=s*(x-X)-y

instance {R : Type*} [CommRing R] [DecidableEq R] (a x y u v s w X Y : R) :
    Decidable (ValidAdd a x y u v s w X Y) := by unfold ValidAdd; infer_instance

theorem hom_two {R F : Type*} [CommRing R] [Field F] (f : R →+* F) : f (2 : R) = 2 := by
  calc
    f (2 : R) = f (1+1) := congrArg f (by norm_num)
    _ = f 1 + f 1 := map_add f _ _
    _ = 2 := by norm_num

theorem hom_three {R F : Type*} [CommRing R] [Field F] (f : R →+* F) : f (3 : R) = 3 := by
  calc
    f (3 : R) = f (2+1) := congrArg f (by norm_num)
    _ = f 2 + f 1 := map_add f _ _
    _ = 3 := by rw [hom_two, map_one]; norm_num

theorem valid_map {R F : Type*} [CommRing R] [Field F] (f : R →+* F)
    {a x y u v s w X Y : R} (h : ValidAdd a x y u v s w X Y) :
    ValidAdd (f a) (f x) (f y) (f u) (f v) (f s) (f w) (f X) (f Y) := by
  obtain ⟨ch,hx,hy⟩ := h
  refine ⟨?_,by simpa using congrArg f hx,by simpa using congrArg f hy⟩
  rcases ch with ⟨xu,yv,unit,sl⟩|⟨unit,sl⟩
  · exact Or.inl ⟨congrArg f xu,congrArg f yv,by simpa only [map_mul, map_one, hom_two] using congrArg f unit,
      by simpa only [map_mul, map_pow, map_add, hom_two, hom_three] using congrArg f sl⟩
  · exact Or.inr ⟨by simpa using congrArg f unit,by simpa using congrArg f sl⟩

def Encodes {F : Type*} [Field F] (a b x y : F) (P : (shortCurve a b).Point) : Prop :=
  ∃ h : (shortCurve a b).Nonsingular x y, P=WeierstrassCurve.Affine.Point.some x y h

theorem start_point {F : Type*} [Field F] {a b x y w : F}
    (eqn : y^2=x^3+a*x+b) (unit : (2*y)*w=1) :
    ∃ P : (shortCurve a b).Point, Encodes a b x y P ∧ P≠0 := by
  have hy : y≠ -y := by
    intro h
    have z : 2*y=0 := by linear_combination h
    rw [z,zero_mul] at unit
    exact zero_ne_one unit
  have he : (shortCurve a b).Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simpa [shortCurve] using eqn
  have hs : (shortCurve a b).Nonsingular x y := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    exact ⟨he,Or.inr (by simpa [shortCurve] using hy)⟩
  exact ⟨_,⟨hs,rfl⟩,WeierstrassCurve.Affine.Point.some_ne_zero hs⟩

theorem add_sound {F : Type*} [Field F] [DecidableEq F] {a b x y u v s w X Y : F}
    {P Q : (shortCurve a b).Point} (hp : Encodes a b x y P) (hq : Encodes a b u v Q)
    (valid : ValidAdd a x y u v s w X Y) : Encodes a b X Y (P+Q) := by
  obtain ⟨hP,rfl⟩ := hp
  obtain ⟨hQ,rfl⟩ := hq
  obtain ⟨choice,hX,hY⟩ := valid
  let W := shortCurve a b
  have g : ¬(x=u ∧ y=W.negY u v) ∧ W.slope x u y v=s := by
    rcases choice with ⟨xu,yv,unit,sl⟩|⟨unit,sl⟩
    · subst u
      subst v
      have den : 2*y≠0 := by intro h; rw [h,zero_mul] at unit; exact zero_ne_one unit
      have ny : y≠W.negY x y := by
        simpa [W,shortCurve,WeierstrassCurve.Affine.negY] using (show y≠ -y by
          intro e
          apply den
          linear_combination e)
      refine ⟨fun h => ny h.2,?_⟩
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl ny]
      have den' : y-W.negY x y=2*y := by
        simp [W,shortCurve,WeierstrassCurve.Affine.negY]; ring
      rw [den']
      simpa [W,shortCurve] using ((eq_div_iff den).2 sl).symm
    · have den : x-u≠0 := by intro h; rw [h,zero_mul] at unit; exact zero_ne_one unit
      have ne : x≠u := sub_ne_zero.mp den
      refine ⟨fun h => ne h.1,?_⟩
      rw [WeierstrassCurve.Affine.slope_of_X_ne ne]
      exact ((eq_div_iff den).2 sl).symm
  have xx : W.addX x u (W.slope x u y v)=X := by
    rw [g.2]
    simpa [W,shortCurve,WeierstrassCurve.Affine.addX] using hX.symm
  have yy : W.addY x u y (W.slope x u y v)=Y := by
    unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
    rw [xx,g.2,hY]
    simp [W,shortCurve]; ring
  have enc : Encodes a b (W.addX x u (W.slope x u y v)) (W.addY x u y (W.slope x u y v))
      (WeierstrassCurve.Affine.Point.some x y hP + WeierstrassCurve.Affine.Point.some u v hQ) :=
    ⟨_,WeierstrassCurve.Affine.Point.add_some g.1⟩
  rwa [xx,yy] at enc

theorem inverse_sum {F : Type*} [Field F] [DecidableEq F] {a b x y : F}
    {P Q : (shortCurve a b).Point} (hp : Encodes a b x y P) (hq : Encodes a b x (-y) Q) :
    Q+P=0 := by
  obtain ⟨hP,rfl⟩ := hp
  obtain ⟨hQ,rfl⟩ := hq
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simp [shortCurve,WeierstrassCurve.Affine.negY])

#print axioms valid_map
#print axioms start_point
#print axioms add_sound
#print axioms inverse_sum
end A154258.Elliptic
