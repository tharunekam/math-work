module
prelude
public import QuarticSingerCoset

@[expose] public section
namespace Erdos41.QuarticSingerPolynomials
open Lean.Grind Erdos41.QuarticSingerCoset
variable {K : Type} [Field K]

private def cubic (a b c d t : K) := a*t*t*t+b*t*t+c*t+d

private theorem cancel_sub {x y z : K} (xy : x≠y) (e : (x-y)*z=0) : z=0 := by
  apply (Field.of_mul_eq_zero e).resolve_left
  intro h
  apply xy
  grind only

private theorem divided {a b c d x y : K} (xy : x≠y)
    (hx : cubic a b c d x=0) (hy : cubic a b c d y=0) :
    a*(x*x+x*y+y*y)+b*(x+y)+c=0 := by
  apply cancel_sub xy
  unfold cubic at *
  grind only

private theorem second {a b c d w x y : K} (wx : w≠x) (wy : w≠y) (xy : x≠y)
    (pw : cubic a b c d w=0) (px : cubic a b c d x=0) (py : cubic a b c d y=0) :
    a*(w+x+y)+b=0 := by
  have l := divided wx pw px
  have r := divided wy pw py
  apply cancel_sub xy
  grind only

private theorem four_roots {a b c d w x y z : K}
    (wx : w≠x) (wy : w≠y) (wz : w≠z) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (pw : cubic a b c d w=0) (px : cubic a b c d x=0)
    (py : cubic a b c d y=0) (pz : cubic a b c d z=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have l := second wx wy xy pw px py
  have r := second wx wz xz pw px pz
  have v := divided wx pw px
  have az : a=0 := by apply cancel_sub yz; grind only
  unfold cubic at pw
  grind only

private theorem conjugate {σ : Cycle K} {a b c d : K}
    (af : Fixed σ a) (bf : Fixed σ b) (cf : Fixed σ c) (df : Fixed σ d)
    {x : K} (e : cubic a b c d x=0) : cubic a b c d (σ.map x)=0 := by
  have eq := congrArg σ.map e
  unfold Fixed at *
  simpa only [cubic,σ.add,σ.mul,σ.zero,af,bf,cf,df] using eq

theorem no_cubic {σ : Cycle K} {t a b c d : K} (tq : ¬Quadratic σ t)
    (af : Fixed σ a) (bf : Fixed σ b) (cf : Fixed σ c) (df : Fixed σ d)
    (e : a*t*t*t+b*t*t+c*t+d=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  change cubic a b c d t=0 at e
  have e1 := conjugate af bf cf df e
  have e2 := conjugate af bf cf df e1
  have e3 := conjugate af bf cf df e2
  have inj (x y : K) (h : σ.map x=σ.map y) : x=y := by
    have q := congrArg (fun z => σ.map (σ.map (σ.map z))) h
    simpa only [σ.fourth] using q
  have wx : t≠σ.map t := by
    intro h
    apply tq
    change σ.map (σ.map t)=t
    rw [← h,← h]
  have wy : t≠τ σ t := fun h => tq h.symm
  have wz : t≠μ σ t := by
    intro h
    apply wx
    exact ((congrArg σ.map h).trans (σ.fourth t)).symm
  have xy : σ.map t≠τ σ t := fun h => wx (inj _ _ h)
  have xz : σ.map t≠μ σ t := fun h => wy (inj _ _ h)
  have yz : τ σ t≠μ σ t := fun h => xy (inj _ _ h)
  exact four_roots wx wy wz xy xz yz e e1 e2 e3

end Erdos41.QuarticSingerPolynomials
#print axioms Erdos41.QuarticSingerPolynomials.no_cubic
