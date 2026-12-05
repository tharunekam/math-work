module
prelude
public import Init.Grind
public import Init.RCases

@[expose] public section
namespace Erdos41.QuarticSingerCoset
open Lean.Grind
variable {K : Type} [Field K]

structure Cycle (K : Type) [Field K] where
  map : K → K
  zero : map 0=0
  one : map 1=1
  add : ∀ x y, map (x+y)=map x+map y
  sub : ∀ x y, map (x-y)=map x-map y
  mul : ∀ x y, map (x*y)=map x*map y
  inv : ∀ x, map x⁻¹=(map x)⁻¹
  fourth : ∀ x, map (map (map (map x)))=x

def τ (σ : Cycle K) (x : K) := σ.map (σ.map x)
def μ (σ : Cycle K) (x : K) := σ.map (τ σ x)
def Fixed (σ : Cycle K) (x : K) := σ.map x=x
def Quadratic (σ : Cycle K) (x : K) := τ σ x=x
def Plane (σ : Cycle K) (t z : K) :=
  ∃ r s c, Fixed σ r ∧ Fixed σ s ∧ Fixed σ c ∧ z=r*t*t+s*t+c
def center (σ : Cycle K) (t : K) := (t-σ.map t)*(t-μ σ t)

private def V (a b c : K) := (a-b)*(b-c)*(c-a)
private def A0 (σ : Cycle K) (t : K) := V (σ.map t) (τ σ t) (μ σ t)
private def A2 (σ : Cycle K) (t : K) := V t (σ.map t) (μ σ t)
private def evenPart (σ : Cycle K) (t z : K) := A0 σ t*z+A2 σ t*τ σ z
private def oddPart (σ : Cycle K) (t z : K) :=
  -(V t (τ σ t) (μ σ t)*σ.map z)-V t (σ.map t) (τ σ t)*μ σ z

private theorem interp (a b c d r s h : K) :
    V b c d*(r*a*a+s*a+h)+V a b d*(r*c*c+s*c+h)
    +(-(V a c d*(r*b*b+s*b+h))-V a b c*(r*d*d+s*d+h))=0 := by
  unfold V
  grind only

private theorem conjugate {σ : Cycle K} {r s c : K}
    (rf : Fixed σ r) (sf : Fixed σ s) (cf : Fixed σ c) (x : K) :
    σ.map (r*x*x+s*x+c)=r*σ.map x*σ.map x+s*σ.map x+c := by
  change σ.map r=r at rf
  change σ.map s=s at sf
  change σ.map c=c at cf
  simp only [σ.add,σ.mul,rf,sf,cf]

private theorem annihilate {σ : Cycle K} {t z : K} (p : Plane σ t z) :
    evenPart σ t z+oddPart σ t z=0 := by
  obtain ⟨r,s,c,rf,sf,cf,h0⟩ := p
  have h1 := (congrArg σ.map h0).trans (conjugate rf sf cf t)
  have h2 := (congrArg σ.map h1).trans (conjugate rf sf cf (σ.map t))
  have h3 := (congrArg σ.map h2).trans (conjugate rf sf cf (τ σ t))
  change τ σ z=r*(τ σ t)*(τ σ t)+s*(τ σ t)+c at h2
  change μ σ z=r*(μ σ t)*(μ σ t)+s*(μ σ t)+c at h3
  unfold evenPart oddPart A0 A2
  rw [h3,h2,h1,h0]
  exact interp _ _ _ _ _ _ _

private theorem twice_mul (σ : Cycle K) (x y : K) : τ σ (x*y)=τ σ x*τ σ y := by
  unfold τ
  simp only [σ.mul]

private theorem even_zero {σ : Cycle K} {t α z : K} (af : Quadratic σ α)
    (an : ¬Fixed σ α) (pz : Plane σ t z) (pa : Plane σ t (α*z)) :
    evenPart σ t z=0 := by
  have h := annihilate pz
  have ha := annihilate pa
  have em : evenPart σ t (α*z)=α*evenPart σ t z := by
    unfold evenPart
    rw [twice_mul,af]
    grind only
  have om : oddPart σ t (α*z)=σ.map α*oddPart σ t z := by
    unfold oddPart μ
    rw [twice_mul,af,σ.mul,σ.mul]
    grind only
  rw [em,om] at ha
  have van : (α-σ.map α)*evenPart σ t z=0 := by grind only
  rcases Field.of_mul_eq_zero van with e|e
  · exfalso; apply an; change σ.map α=α; grind only
  · exact e

private theorem nonzero_mul {x y : K} (hx : x≠0) (hy : y≠0) : x*y≠0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy
private theorem nonzero_sub {x y : K} (h : x≠y) : x-y≠0 :=
  fun eq => h (by grind only)

private theorem distinct {σ : Cycle K} {t : K} (tq : ¬Quadratic σ t) :
    t≠σ.map t ∧ σ.map t≠μ σ t ∧ μ σ t≠t := by
  have one : t≠σ.map t := by
    intro h
    apply tq
    change σ.map (σ.map t)=t
    rw [← h,← h]
  have two : σ.map t≠μ σ t := by
    intro h
    apply tq
    exact (congrArg σ.map h).trans (σ.fourth t)
  have three : μ σ t≠t := by
    intro h
    apply one
    exact (σ.fourth t).symm.trans (congrArg σ.map h)
  exact ⟨one,two,three⟩

private theorem center_even (σ : Cycle K) (t : K) : evenPart σ t (center σ t)=0 := by
  unfold evenPart center A0 A2 V μ τ
  simp only [σ.mul,σ.sub,σ.fourth]
  grind only

private theorem twice_nonzero {σ : Cycle K} {x : K} (h : x≠0) : τ σ x≠0 := by
  intro eq
  have z := congrArg (τ σ) eq
  apply h
  simpa only [τ,σ.fourth,σ.zero] using z

/-- All nontrivial quadratic-subfield fibers occupy this same explicit
coset. No splitting of the quadratics is required for the conclusion. -/
theorem quadratic_shift_coset {σ : Cycle K} {t α z : K} (tq : ¬Quadratic σ t)
    (af : Quadratic σ α) (an : ¬Fixed σ α) (pz : Plane σ t z) (pa : Plane σ t (α*z)) :
    ∃ k, Quadratic σ k ∧ z=center σ t*k := by
  obtain ⟨n1,n2,n3⟩ := distinct tq
  have cn : center σ t≠0 := nonzero_mul (nonzero_sub n1) (nonzero_sub (Ne.symm n3))
  have bn : A2 σ t≠0 := nonzero_mul (nonzero_mul (nonzero_sub n1) (nonzero_sub n2)) (nonzero_sub n3)
  have ez := even_zero af an pz pa
  have ew := center_even σ t
  unfold evenPart at ez ew
  have eq : A2 σ t*(τ σ z*center σ t-z*τ σ (center σ t))=0 := by grind only
  have rel := (Field.of_mul_eq_zero eq).resolve_left bn
  let k := z*(center σ t)⁻¹
  have ki : k*center σ t=z := by
    have xi := Field.inv_mul_cancel cn
    unfold k
    grind only
  have kiτ := congrArg (τ σ) ki
  rw [twice_mul] at kiτ
  have van : (center σ t*τ σ (center σ t))*(τ σ k-k)=0 := by grind only
  have kk := (Field.of_mul_eq_zero van).resolve_left (nonzero_mul cn (twice_nonzero cn))
  exact ⟨k,by change τ σ k=k; grind only,by grind only⟩

/-- Outside the quadratic subfield, two plane-intersection sites cannot
have a non-scalar ratio in the quadratic subfield. -/
theorem transverse_ratio {σ : Cycle K} {t α z d : K} (tq : ¬Quadratic σ t)
    (an : ¬Quadratic σ α) (zn : z≠0) (dq : Quadratic σ d)
    (pz : Plane σ t z) (pd : Plane σ t (d*z))
    (pa : Plane σ t (α*z)) (pad : Plane σ t (d*(α*z))) : Fixed σ d := by
  rcases Classical.em (Fixed σ d) with h|dn
  · exact h
  · have ez := even_zero dq dn pz pd
    have ea := even_zero dq dn pa pad
    unfold evenPart at ez ea
    rw [twice_mul] at ea
    obtain ⟨n1,n2,n3⟩ := distinct tq
    have bn : A2 σ t≠0 := nonzero_mul (nonzero_mul (nonzero_sub n1) (nonzero_sub n2)) (nonzero_sub n3)
    have vanish : (A2 σ t*τ σ z)*(τ σ α-α)=0 := by grind only
    have h := (Field.of_mul_eq_zero vanish).resolve_left (nonzero_mul bn (twice_nonzero zn))
    exfalso; apply an; change τ σ α=α; grind only

end Erdos41.QuarticSingerCoset
#print axioms Erdos41.QuarticSingerCoset.quadratic_shift_coset
#print axioms Erdos41.QuarticSingerCoset.transverse_ratio
