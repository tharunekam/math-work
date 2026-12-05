module
prelude
public import QuarticSingerLine
public import QuarticProjectiveLine

@[expose] public section
namespace Erdos41.QuarticSingerFibers
open Lean.Grind Erdos41.QuarticSingerCoset Erdos41.QuarticSingerLine Erdos41.QuarticProjectiveLine
variable {K : Type} [Field K] {σ : Cycle K}

def Equivalent (σ : Cycle K) (x y : K) := ∃ k, Fixed σ k ∧ k≠0 ∧ x=k*y
def cls (σ : Cycle K) (x : K) : Quot (Equivalent σ) := Quot.mk _ x

structure Site (σ : Cycle K) (θ l : K) where
  val : K
  nz : val≠0
  plane : Plane σ θ val
  shifted : Plane σ θ (l*val)

private theorem nonzero_mul {x y : K} (hx : x≠0) (hy : y≠0) : x*y≠0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy

private theorem cancel_left {u x y : K} (uz : u≠0) (e : u*x=u*y) : x=y := by
  have h : u*(x-y)=0 := by grind only
  have z := (Field.of_mul_eq_zero h).resolve_left uz
  grind only

private theorem fixed_mul {x y : K} (xf : Fixed σ x) (yf : Fixed σ y) : Fixed σ (x*y) := by
  unfold Fixed at *
  rw [σ.mul,xf,yf]
private theorem fixed_inv {x : K} (xf : Fixed σ x) : Fixed σ x⁻¹ := by
  unfold Fixed at *
  rw [σ.inv,xf]

private theorem map_nonzero {x : K} (hx : x≠0) : σ.map x≠0 := by
  intro h
  have e := congrArg (fun a => σ.map (σ.map (σ.map a))) h
  exact hx (by simpa only [σ.zero,σ.fourth] using e)

private def ratio (x y : K) : K := y*x⁻¹
private theorem ratio_spec {x : K} (xn : x≠0) (y : K) : ratio x y*x=y := by
  have xi := Field.inv_mul_cancel xn
  unfold ratio
  grind only

private theorem fixed_ratio {x y : K} (xn : x≠0) :
    Fixed σ (ratio x y) ↔ x*σ.map y-y*σ.map x=0 := by
  have e := ratio_spec xn y
  have se := congrArg σ.map e
  rw [σ.mul] at se
  constructor
  · intro h
    unfold Fixed at h
    grind only
  · intro h
    unfold Fixed
    apply cancel_left (nonzero_mul xn (map_nonzero (σ:=σ) xn))
    grind only

private theorem ratio_nonquadratic {θ l : K} (tq : ¬Quadratic σ θ) (lq : ¬Quadratic σ l)
    (x y : Site σ θ l) (d : x.val*σ.map y.val-y.val*σ.map x.val≠0) :
    ¬Quadratic σ (ratio x.val y.val) := by
  have e := ratio_spec x.nz y.val
  have p : Plane σ θ (ratio x.val y.val*x.val) := e.symm ▸ y.plane
  have el : ratio x.val y.val*(l*x.val)=l*y.val := by grind only
  have q : Plane σ θ (ratio x.val y.val*(l*x.val)) := el.symm ▸ y.shifted
  intro sq
  exact d ((fixed_ratio x.nz).mp (transverse_ratio tq lq x.nz sq x.plane p x.shifted q))

private theorem normalized_span {θ l : K} (lf : ¬Fixed σ l) (x y z : Site σ θ l)
    (d : x.val*σ.map y.val-y.val*σ.map x.val≠0) :
    ∃ (p : Point σ) (k : K), Fixed σ k ∧ k≠0 ∧
      z.val=k*(x.val*evaluate p (ratio x.val y.val) 1) := by
  obtain ⟨a,b,af,bf,h⟩ := intersection_span lf d x.plane y.plane z.plane x.shifted y.shifted z.shifted
  rcases Classical.em (b=0) with bz|bn
  · have an : a≠0 := by intro eq; apply z.nz; grind only
    refine ⟨none,a,af,an,?_⟩
    unfold evaluate u v
    grind only
  · have ep := ratio_spec bn a
    have e := ratio_spec x.nz y.val
    have pf : Fixed σ (ratio b a) := fixed_mul af (fixed_inv bf)
    refine ⟨some ⟨ratio b a,pf⟩,b,bf,bn,?_⟩
    unfold evaluate u v
    grind only

private theorem all_one {θ l : K} (x y : Site σ θ l) (d : x.val*σ.map y.val-y.val*σ.map x.val=0) :
    cls σ y.val=cls σ x.val := by
  have e := ratio_spec x.nz y.val
  have zn : ratio x.val y.val≠0 := by intro h; apply y.nz; grind only
  exact Quot.sound ⟨_,(fixed_ratio x.nz).mpr d,zn,e.symm⟩

private theorem from_labels {t g : K} (tq : ¬Quadratic σ t) (gn : g≠0)
    {T : Type} (val : T→K) (p : T→Point σ) (w : T→K)
    (wf : ∀ x, Fixed σ (w x)) (wn : ∀ x, w x≠0)
    (spec : ∀ x, val x=w x*(g*evaluate (p x) t 1))
    (a b c d e f : T) {k : K} (kf : Fixed σ k) (kn : k≠0)
    (h : val a*val b*val c=k*(val d*val e*val f)) :
    [cls σ (val a),cls σ (val b),cls σ (val c)].Perm [cls σ (val d),cls σ (val e),cls σ (val f)] := by
  let A := w a*w b*w c
  let B := k*(w d*w e*w f)
  have An : A≠0 := nonzero_mul (nonzero_mul (wn a) (wn b)) (wn c)
  have Bn : B≠0 := nonzero_mul kn (nonzero_mul (nonzero_mul (wn d) (wn e)) (wn f))
  have Af : Fixed σ A := fixed_mul (fixed_mul (wf a) (wf b)) (wf c)
  have Bf : Fixed σ B := fixed_mul kf (fixed_mul (fixed_mul (wf d) (wf e)) (wf f))
  have fact := ratio_spec An B
  have Rf : Fixed σ (ratio A B) := fixed_mul Bf (fixed_inv Af)
  have Rn : ratio A B≠0 := by intro eq; apply Bn; grind only
  have ggg := nonzero_mul (nonzero_mul gn gn) gn
  have raw : evaluate (p a) t 1*evaluate (p b) t 1*evaluate (p c) t 1=
      ratio A B*(evaluate (p d) t 1*evaluate (p e) t 1*evaluate (p f) t 1) := by
    apply cancel_left An
    apply cancel_left ggg
    rw [spec a,spec b,spec c,spec d,spec e,spec f] at h
    unfold A B at *
    grind only
  let F (q : Point σ) := cls σ (g*evaluate q t 1)
  have tc (x : T) : F (p x)=cls σ (val x) :=
    (Quot.sound (r:=Equivalent σ) ⟨w x,wf x,wn x,spec x⟩).symm
  have per := (projective_b3 tq Rf Rn raw).map F
  simpa only [List.map_cons,List.map_nil,tc] using per

/-- Every transverse shift fiber in the quartic projective plane is B₃
modulo fixed scalar equivalence. All six representatives are arbitrary
nonzero actual plane sites. -/
theorem transverse_fiber_b3 {θ l k : K} (tq : ¬Quadratic σ θ) (lq : ¬Quadratic σ l)
    (kf : Fixed σ k) (kn : k≠0) (a b c d e f : Site σ θ l)
    (h : a.val*b.val*c.val=k*(d.val*e.val*f.val)) :
    [cls σ a.val,cls σ b.val,cls σ c.val].Perm [cls σ d.val,cls σ e.val,cls σ f.val] := by
  rcases Classical.em (∃ y : Site σ θ l, a.val*σ.map y.val-y.val*σ.map a.val≠0) with y|ny
  · obtain ⟨y,ind⟩ := y
    have rat := ratio_nonquadratic tq lq a y ind
    have lf : ¬Fixed σ l := by
      intro hl
      apply lq
      change σ.map (σ.map l)=l
      rw [hl,hl]
    let reps := fun z : Site σ θ l => normalized_span lf a y z ind
    let label (z : Site σ θ l) := Classical.choose (reps z)
    let wt (z : Site σ θ l) := Classical.choose (Classical.choose_spec (reps z))
    have ws (z : Site σ θ l) : Fixed σ (wt z) ∧ wt z≠0 ∧
        z.val=wt z*(a.val*evaluate (label z) (ratio a.val y.val) 1) :=
      Classical.choose_spec (Classical.choose_spec (reps z))
    exact from_labels rat a.nz Site.val label wt (fun z => (ws z).1) (fun z => (ws z).2.1)
      (fun z => (ws z).2.2) a b c d e f kf kn h
  · have same (y : Site σ θ l) : cls σ y.val=cls σ a.val := by
      apply all_one
      apply Classical.byContradiction
      intro ind
      exact ny ⟨y,ind⟩
    rw [same b,same c,same d,same e,same f]
    exact .refl _

end Erdos41.QuarticSingerFibers
#print axioms Erdos41.QuarticSingerFibers.transverse_fiber_b3
