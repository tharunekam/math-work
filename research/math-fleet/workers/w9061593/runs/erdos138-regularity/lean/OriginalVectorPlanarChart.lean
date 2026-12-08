import NestedOriginalPhysicalStep
import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- Simultaneous models of a vector on one true original marked rectangle.
Geometry lives in the input prime. Index polynomials take their values
in the independent output prime, which permits interval rebasing. -/
structure OriginalVectorPlanarChart {I : Type*} (p out B : ℕ) [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → I → ZMod out) (δ : ℝ) where
  K : ℕ
  width : B≤K
  positive : 0<K
  w : ℕ
  h : ℕ
  xspan : K≤w ∧ w<2*K
  yspan : K≤h ∧ h<2*K
  base : Fin 2 → ZMod p
  q : ZMod p
  qne : q≠0
  drift : 48*(q.val*K)≤p
  marks : Finset (Fin w × Fin h)
  dense : δ*((w*h:ℕ):ℝ)≤marks.card
  J : ℕ
  jp : 0<J
  a : Fin J → I → ZMod out
  b : Fin J → I → ZMod out
  c : Fin J → I → ZMod out
  e : Fin J → I → ZMod out
  faithful : ∀ z ∈ marks,
    let site : Fin 2 → ZMod p := ![base 0+q*(z.1.val:ZMod p),base 1+q*(z.2.val:ZMod p)]
    site ∈ A ∧ ∃ j, ∀ i, ξ site i = a j i+(z.1.val:ZMod out)*b j i+
      (z.2.val:ZMod out)*c j i+((z.1.val:ZMod out)*(z.2.val:ZMod out))*e j i

/-- Lift genuine simultaneous vector models of the inherited index
rectangle through the original input coordinate chart. All coordinates
use the same label and each marked site is an original physical site. -/
theorem vector_original_planar_physical_lift {I : Type*} {p out W H K B J w h d : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → I → ZMod out)
    (base : Fin 2 → ZMod p) (q : ZMod p) (qn : q≠0)
    (dp : 0<d) (kp : 0<K) (width : B≤K) (oldRoom : d*K≤W) (drift : 48*(q.val*W)≤p)
    (wl : K≤w) (wh : w<2*K) (hl : K≤h) (hh : h<2*K)
    (S : Finset (Fin W × Fin H)) (marks : Finset (Fin w × Fin h)) (x₀ y₀ : ℕ)
    {δ : ℝ} (mass : δ*((w*h:ℕ):ℝ)≤marks.card) (jp : 0<J) (a b c e : Fin J → I → ZMod out) :
    let parent := fun t : Fin W × Fin H =>
      (![base 0+q*(t.1.val:ZMod p),base 1+q*(t.2.val:ZMod p)] : Fin 2 → ZMod p)
    (∀ t ∈ S, parent t ∈ A) →
    (∀ z ∈ marks, ∃ t ∈ S, t.1.val=x₀+z.1.val*d ∧ t.2.val=y₀+z.2.val*d ∧ ∃ j, ∀ i,
      ξ (parent t) i=a j i+(z.1.val:ZMod out)*b j i+(t.2.val:ZMod out)*c j i+
        ((z.1.val:ZMod out)*(t.2.val:ZMod out))*e j i) →
    ∃ C : OriginalVectorPlanarChart p out B A ξ δ, C.J=J := by
  classical
  intro parent inside known
  let step := q*(d:ZMod p)
  let origin : Fin 2 → ZMod p := ![base 0+q*(x₀:ZMod p),base 1+q*(y₀:ZMod p)]
  obtain ⟨nz,_,span⟩ := nested_original_physical_step (C:=48) q qn (by decide) dp kp oldRoom drift
  let child := fun z : Fin w × Fin h =>
    (![origin 0+step*(z.1.val:ZMod p),origin 1+step*(z.2.val:ZMod p)] : Fin 2 → ZMod p)
  have coord (z : Fin w × Fin h) (t : Fin W × Fin H)
      (sx : t.1.val=x₀+z.1.val*d) (sy : t.2.val=y₀+z.2.val*d) : child z=parent t := by
    funext j
    apply (Fin.forall_fin_two.mpr ?_) j
    constructor
    · change (base 0+q*(x₀:ZMod p))+(q*(d:ZMod p))*(z.1.val:ZMod p)=base 0+q*(t.1.val:ZMod p)
      rw [sx,Nat.cast_add,Nat.cast_mul]
      ring
    · change (base 1+q*(y₀:ZMod p))+(q*(d:ZMod p))*(z.2.val:ZMod p)=base 1+q*(t.2.val:ZMod p)
      rw [sy,Nat.cast_add,Nat.cast_mul]
      ring
  refine ⟨{
    K:=K,width:=width,positive:=kp,w:=w,h:=h,xspan:=⟨wl,wh⟩,yspan:=⟨hl,hh⟩
    base:=origin,q:=step,qne:=nz,drift:=span,marks:=marks,dense:=mass,J:=J,jp:=jp
    a:=fun j i => a j i+(y₀:ZMod out)*c j i
    b:=fun j i => b j i+(y₀:ZMod out)*e j i
    c:=fun j i => (d:ZMod out)*c j i
    e:=fun j i => (d:ZMod out)*e j i
    faithful:=?_},rfl⟩
  intro z hz
  obtain ⟨t,ht,sx,sy,j,agrees⟩ := known z hz
  change child z ∈ A ∧ _
  refine ⟨(coord z t sx sy).symm ▸ inside t ht,j,?_⟩
  intro i
  change ξ (child z) i=_
  rw [coord z t sx sy,agrees i,sy,Nat.cast_add,Nat.cast_mul]
  ring

end E138Regularity.PhysicalProbeSampling
