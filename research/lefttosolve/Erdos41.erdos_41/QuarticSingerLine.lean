module
prelude
public import QuarticSingerPlanes

@[expose] public section
namespace Erdos41.QuarticSingerLine
open Lean.Grind Erdos41.QuarticSingerCoset
variable {K : Type} [Field K]

private def det (a b c d e f g h i : K) : K :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

private def moore (σ : Cycle K) (x y z : K) : K :=
  det x y z (σ.map x) (σ.map y) (σ.map z) (τ σ x) (τ σ y) (τ σ z)

private def vand (a b c : K) : K := (a-b)*(a-c)*(b-c)

private def eval (r s t x : K) := r*x*x+s*x+t

private theorem evaldet (a b c r s t p q h u v w : K) :
    det (eval r s t a) (eval p q h a) (eval u v w a)
      (eval r s t b) (eval p q h b) (eval u v w b)
      (eval r s t c) (eval p q h c) (eval u v w c)
    = vand a b c*det r p u s q v t h w := by
  unfold det eval vand
  grind only

private theorem fixed_det (σ : Cycle K) {a b c d e f g h i : K}
    (ha : Fixed σ a) (hb : Fixed σ b) (hc : Fixed σ c)
    (hd : Fixed σ d) (he : Fixed σ e) (hf : Fixed σ f)
    (hg : Fixed σ g) (hh : Fixed σ h) (hi : Fixed σ i) :
    Fixed σ (det a b c d e f g h i) := by
  unfold Fixed at *
  simp only [det,σ.add,σ.sub,σ.mul,ha,hb,hc,hd,he,hf,hg,hh,hi]

private theorem evalmap {σ : Cycle K} {r s c : K} (hr : Fixed σ r)
    (hs : Fixed σ s) (hc : Fixed σ c) (a : K) :
    σ.map (eval r s c a)=eval r s c (σ.map a) := by
  unfold Fixed at *
  simp only [eval,σ.add,σ.mul,hr,hs,hc]

private theorem columns {σ : Cycle K} {θ x y z : K}
    (px : Plane σ θ x) (py : Plane σ θ y) (pz : Plane σ θ z) :
    ∃ d, Fixed σ d ∧ moore σ x y z=vand θ (σ.map θ) (τ σ θ)*d := by
  obtain ⟨r,s,t,hr,hs,ht,hx⟩ := px
  obtain ⟨p,q,h,hp,hq,hh,hy⟩ := py
  obtain ⟨u,v,w,hu,hv,hw,hz⟩ := pz
  change x=eval r s t θ at hx
  change y=eval p q h θ at hy
  change z=eval u v w θ at hz
  refine ⟨_,fixed_det σ hr hp hu hs hq hv ht hh hw,?_⟩
  rw [hx,hy,hz]
  unfold moore τ
  simp only [evalmap hr hs ht,evalmap hp hq hh,evalmap hu hv hw]
  exact evaldet _ _ _ _ _ _ _ _ _ _ _ _

private theorem nonzero_mul {x y : K} (hx : x≠0) (hy : y≠0) : x*y≠0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy

private theorem map_nonzero {σ : Cycle K} {x : K} (hx : x≠0) : σ.map x≠0 := by
  intro eq
  have h := congrArg (fun z => σ.map (σ.map (σ.map z))) eq
  apply hx
  simpa only [σ.fourth,σ.zero] using h

private theorem cancel_left {u v w : K} (hu : u≠0) (h : u*v=u*w) : v=w := by
  have q : u*(v-w)=0 := by grind only
  have q' := (Field.of_mul_eq_zero q).resolve_left hu
  grind only

private theorem scaled (σ : Cycle K) (l x y z : K) :
    moore σ (l*x) (l*y) (l*z)=(l*σ.map l*τ σ l)*moore σ x y z := by
  unfold moore det τ
  simp only [σ.mul]
  grind only

private theorem nonscalar_norm {σ : Cycle K} {l : K} (ln : ¬Fixed σ l) :
    ¬Fixed σ (l*σ.map l*τ σ l) := by
  have lz : l≠0 := by
    intro eq
    apply ln
    rw [eq]
    exact σ.zero
  intro h
  unfold Fixed at h
  simp only [σ.mul] at h
  have nz := nonzero_mul (map_nonzero (σ:=σ) lz) (map_nonzero (σ:=σ) (map_nonzero (σ:=σ) lz))
  have eq : (σ.map l*τ σ l)*μ σ l=(σ.map l*τ σ l)*l := by
    unfold μ τ at *
    grind only
  have back := congrArg σ.map (cancel_left nz eq)
  apply ln
  exact back.symm.trans (σ.fourth l)

theorem intersection_dependent {σ : Cycle K} {θ l x y z : K} (ln : ¬Fixed σ l)
    (px : Plane σ θ x) (py : Plane σ θ y) (pz : Plane σ θ z)
    (qx : Plane σ θ (l*x)) (qy : Plane σ θ (l*y)) (qz : Plane σ θ (l*z)) :
    x*(σ.map y*τ σ z-σ.map z*τ σ y)-y*(σ.map x*τ σ z-σ.map z*τ σ x)
      +z*(σ.map x*τ σ y-σ.map y*τ σ x)=0 := by
  change moore σ x y z=0
  obtain ⟨d,df,hd⟩ := columns px py pz
  obtain ⟨e,ef,he⟩ := columns qx qy qz
  rw [scaled,hd] at he
  rcases Classical.em (vand θ (σ.map θ) (τ σ θ)=0) with vt|vn
  · rw [hd,vt]; grind only
  rcases Classical.em (d=0) with dt|dn
  · rw [hd,dt]; grind only
  let n := l*σ.map l*τ σ l
  have eq : n*d=e := by
    apply cancel_left vn
    unfold n
    grind only
  have seq := congrArg σ.map eq
  unfold Fixed at df ef
  rw [σ.mul,df,ef] at seq
  have nfix : Fixed σ n := by
    apply cancel_left dn
    grind only
  exact False.elim (nonscalar_norm ln nfix)

private theorem fixed_coordinates {σ : Cycle K} {x y z a b : K}
    (nz : x*σ.map y-y*σ.map x≠0)
    (e0 : a*x+b*y=z) (e1 : a*σ.map x+b*σ.map y=σ.map z)
    (e2 : a*τ σ x+b*τ σ y=τ σ z) : Fixed σ a ∧ Fixed σ b := by
  have f1 := congrArg σ.map e0
  have f2 := congrArg σ.map e1
  simp only [σ.add,σ.mul] at f1 f2
  unfold τ at e2
  have ne := map_nonzero (σ:=σ) nz
  simp only [σ.sub,σ.mul] at ne
  constructor
  · unfold Fixed
    apply cancel_left ne
    grind only
  · unfold Fixed
    apply cancel_left ne
    grind only

/-- Two projectively distinct common sites span the entire intersection
over the fixed field. The nonzero determinant is the cross-multiplied
condition that their ratio is not a fixed scalar. -/
theorem intersection_span {σ : Cycle K} {θ l x y z : K} (ln : ¬Fixed σ l)
    (nz : x*σ.map y-y*σ.map x≠0)
    (px : Plane σ θ x) (py : Plane σ θ y) (pz : Plane σ θ z)
    (qx : Plane σ θ (l*x)) (qy : Plane σ θ (l*y)) (qz : Plane σ θ (l*z)) :
    ∃ a b, Fixed σ a ∧ Fixed σ b ∧ z=a*x+b*y := by
  have rel := intersection_dependent ln px py pz qx qy qz
  let D := x*σ.map y-y*σ.map x
  let a := D⁻¹*(z*σ.map y-y*σ.map z)
  let b := D⁻¹*(x*σ.map z-z*σ.map x)
  have di : D⁻¹*D=1 := Field.inv_mul_cancel nz
  have da : D*a=z*σ.map y-y*σ.map z := by unfold a; grind only
  have db : D*b=x*σ.map z-z*σ.map x := by unfold b; grind only
  have h0 : a*x+b*y=z := by
    apply cancel_left (u:=D) nz
    unfold D at *
    grind only
  have h1 : a*σ.map x+b*σ.map y=σ.map z := by
    apply cancel_left (u:=D) nz
    unfold D at *
    grind only
  have h2 : a*τ σ x+b*τ σ y=τ σ z := by
    apply cancel_left (u:=D) nz
    unfold D at *
    grind only
  obtain ⟨af,bf⟩ := fixed_coordinates nz h0 h1 h2
  exact ⟨a,b,af,bf,h0.symm⟩

end Erdos41.QuarticSingerLine
#print axioms Erdos41.QuarticSingerLine.intersection_dependent
#print axioms Erdos41.QuarticSingerLine.intersection_span
