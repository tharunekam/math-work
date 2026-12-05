module
prelude
public import CyclicCubicRoots

@[expose] public section
namespace Erdos41.BosePairFibers
open Lean.Grind CyclicCubicRoots
variable {K : Type} [Field K]

def Linear (σ : Cycle K) (t z : K) : Prop :=
  ∃ a b, Fixed σ a ∧ Fixed σ b ∧ z=a*t+b
def Monic (σ : Cycle K) (t z : K) : Prop :=
  ∃ a b, Fixed σ a ∧ Fixed σ b ∧ z=t*t+a*t+b
def PairSite (σ : Cycle K) (t z : K) : Prop :=
  ∃ a b, Fixed σ a ∧ Fixed σ b ∧ z=(t+a)*(t+b)
def Fiber (σ : Cycle K) (t α z : K) : Prop :=
  PairSite σ t z ∧ PairSite σ t (α*z)

private theorem nonzero {x y : K} (hx : x≠0) (hy : y≠0) :
    x*y≠0 := fun h => (Field.of_mul_eq_zero h).elim hx hy

private theorem map_nonzero {σ : Cycle K} {x : K} (hx : x≠0) : σ.map x≠0 := by
  intro h
  have step := congrArg (fun z => σ.map (σ.map z)) h
  apply hx
  simpa only [σ.third,σ.zero] using step

private theorem monic {σ : Cycle K} {t z : K} (p : PairSite σ t z) : Monic σ t z := by
  obtain ⟨a,b,af,bf,rfl⟩ := p
  exact ⟨a+b,a*b,fixed_add af bf,fixed_mul af bf,by grind only⟩

private theorem linear_sub {σ : Cycle K} {t x y : K} (px : Monic σ t x) (py : Monic σ t y) :
    Linear σ t (x-y) := by
  obtain ⟨a,b,af,bf,rfl⟩ := px
  obtain ⟨c,d,cf,df,rfl⟩ := py
  exact ⟨a-c,b-d,fixed_sub af cf,fixed_sub bf df,by grind only⟩

private def wedge (σ : Cycle K) (x y : K) := x*σ.map y-y*σ.map x

private theorem wedge_scalar {σ : Cycle K} {t x y : K} (lx : Linear σ t x) (ly : Linear σ t y) :
    ∃ d, Fixed σ d ∧ wedge σ x y=d*(t-σ.map t) := by
  obtain ⟨a,b,af,bf,rfl⟩ := lx
  obtain ⟨c,d,cf,df,rfl⟩ := ly
  refine ⟨a*d-b*c,fixed_sub (fixed_mul af df) (fixed_mul bf cf),?_⟩
  unfold wedge
  rw [σ.add,σ.add,σ.mul,σ.mul,af,bf,cf,df]
  grind only

private theorem cancel_fixed {σ : Cycle K} {d x : K} (df : Fixed σ d)
    (dn : d≠0) (fx : Fixed σ (d*x)) : Fixed σ x := by
  change σ.map (d*x)=d*x at fx
  rw [σ.mul,df] at fx
  exact cancel_left dn fx

private theorem second_iff {σ : Cycle K} {x : K} (h : σ.map (σ.map x)=x) : Fixed σ x :=
  ((congrArg σ.map h).symm).trans (σ.third x)

private theorem shifted_wedge {σ : Cycle K} (α x y : K) :
    wedge σ (α*x) (α*y)=(α*σ.map α)*wedge σ x y := by
  unfold wedge
  rw [σ.mul,σ.mul]
  grind only

/-- Two simultaneous directions in the linear polynomial planes are scalar
proportional. The determinant with a conjugate replaces dimension counting. -/
theorem proportional {σ : Cycle K} {t α x y : K} (tn : ¬Fixed σ t) (an : ¬Fixed σ α)
    (xn : x≠0) (lx : Linear σ t x) (ly : Linear σ t y)
    (ax : Linear σ t (α*x)) (ay : Linear σ t (α*y)) :
    ∃ k, Fixed σ k ∧ y=k*x := by
  obtain ⟨d,df,dd⟩ := wedge_scalar lx ly
  obtain ⟨e,ef,ee⟩ := wedge_scalar ax ay
  have tne : t-σ.map t≠0 := by intro h; apply tn; change σ.map t=t; grind only
  have relation : (t-σ.map t)*e=(t-σ.map t)*(d*(α*σ.map α)) := by
    rw [shifted_wedge,dd] at ee
    grind only
  have reduced := cancel_left tne relation
  have dz : d=0 := by
    rcases Classical.em (d=0) with h|dn
    · exact h
    · exfalso
      have fp : Fixed σ (α*σ.map α) := cancel_fixed df dn (reduced ▸ ef)
      change σ.map (α*σ.map α)=α*σ.map α at fp
      rw [σ.mul] at fp
      have anz : α≠0 := fun h => an (h ▸ σ.zero)
      have sn := map_nonzero (σ:=σ) anz
      have ret : σ.map α*σ.map (σ.map α)=σ.map α*α := by grind only
      exact an (second_iff (cancel_left sn ret))
  have wz : x*σ.map y-y*σ.map x=0 := by
    change wedge σ x y=0
    rw [dd,dz]
    grind only
  let k := y*x⁻¹
  have kx : k*x=y := by
    have xi := Field.inv_mul_cancel xn
    unfold k
    grind only
  have m := congrArg σ.map kx
  rw [σ.mul] at m
  have rel : x*(σ.map y)=x*(σ.map x*k) := by grind only
  have lim := cancel_left xn rel
  have sr : σ.map x*σ.map k=σ.map x*k := by grind only
  exact ⟨k,cancel_left (map_nonzero xn) sr,kx.symm⟩

private theorem nonscalar_shift {σ : Cycle K} {t α z : K} (tn : ¬Fixed σ t)
    (ne : α≠1) (f : Fiber σ t α z) : ¬Fixed σ α := by
  intro af
  obtain ⟨a,b,af1,bf,hz⟩ := monic f.1
  obtain ⟨c,d,cf,df,hw⟩ := monic f.2
  rw [hz] at hw
  have root : (α-1)*t*t+(α*a-c)*t+(α*b-d)=0 := by grind only
  have r := no_quadratic tn (fixed_sub af σ.one) (fixed_sub (fixed_mul af af1) cf)
    (fixed_sub (fixed_mul af bf) df) root
  exact ne (by grind only)

private theorem base_nonfixed {σ : Cycle K} {t p x ξ : K} (tn : ¬Fixed σ t)
    (zp : Monic σ t p) (lx : Linear σ t x) (eq : ξ*x=p) : ¬Fixed σ ξ := by
  intro xf
  obtain ⟨a,b,af,bf,hp⟩ := zp
  obtain ⟨u,v,uf,vf,hx⟩ := lx
  rw [hp,hx] at eq
  have root : (1:K)*t*t+(a-ξ*u)*t+(b-ξ*v)=0 := by grind only
  have r := no_quadratic tn σ.one (fixed_sub af (fixed_mul xf uf)) (fixed_sub bf (fixed_mul xf vf)) root
  exact Field.zero_ne_one r.1.symm

/-- Any nonidentity fiber with two known sites is contained in a nonzero
multiplicative translate of a cubic Bose line. -/
theorem fiber_line {σ : Cycle K} {t α p q : K} (tn : ¬Fixed σ t) (ne : α≠1)
    (fp : Fiber σ t α p) (fq : Fiber σ t α q) (qp : q≠p) :
    ∃ x ξ, x≠0 ∧ ¬Fixed σ ξ ∧ ∀ {z : K}, Fiber σ t α z →
      ∃ k, Fixed σ k ∧ z=x*(ξ+k) := by
  have an := nonscalar_shift tn ne fp
  let x := q-p
  have xn : x≠0 := by intro h; apply qp; unfold x at h; grind only
  have lx : Linear σ t x := linear_sub (monic fq.1) (monic fp.1)
  have ax : Linear σ t (α*x) := by
    have h := linear_sub (monic fq.2) (monic fp.2)
    rw [show α*x=α*q-α*p by unfold x; grind only]
    exact h
  let ξ := p*x⁻¹
  have xe : ξ*x=p := by
    have xi := Field.inv_mul_cancel xn
    unfold ξ
    grind only
  refine ⟨x,ξ,xn,base_nonfixed tn (monic fp.1) lx xe,?_⟩
  intro z fz
  have ly := linear_sub (monic fz.1) (monic fp.1)
  have ay : Linear σ t (α*(z-p)) := by
    rw [show α*(z-p)=α*z-α*p by grind only]
    exact linear_sub (monic fz.2) (monic fp.2)
  obtain ⟨k,kf,eq⟩ := proportional tn an xn lx ly ax ay
  exact ⟨k,kf,by grind only⟩

/-- Full B₃ uniqueness in every nonidentity multiplicative pair-shift
fiber, including true, transverse and inseparable loci in all characteristics. -/
theorem fiber_b3 {σ : Cycle K} {t α p q r u v w : K} (tn : ¬Fixed σ t) (ne : α≠1)
    (fp : Fiber σ t α p) (fq : Fiber σ t α q) (fr : Fiber σ t α r)
    (fu : Fiber σ t α u) (fv : Fiber σ t α v) (fw : Fiber σ t α w)
    (eq : p*q*r=u*v*w) : [p,q,r].Perm [u,v,w] := by
  rcases Classical.em (∃ s, Fiber σ t α s ∧ s≠p) with existsSite|allSame
  · obtain ⟨s,fs,sp⟩ := existsSite
    obtain ⟨x,ξ,xn,ξn,H⟩ := fiber_line tn ne fp fs sp
    obtain ⟨i,fi,pi⟩ := H fp
    obtain ⟨j,fj,qj⟩ := H fq
    obtain ⟨k,fk,rk⟩ := H fr
    obtain ⟨a,fa,ua⟩ := H fu
    obtain ⟨b,fb,vb⟩ := H fv
    obtain ⟨c,fc,wc⟩ := H fw
    rw [pi,qj,rk,ua,vb,wc] at eq
    have packed (d e f : K) : x*(ξ+d)*(x*(ξ+e))*(x*(ξ+f)) =
        (x*x*x)*((ξ+d)*(ξ+e)*(ξ+f)) := by grind only
    rw [packed,packed] at eq
    have m := cancel_left (nonzero (nonzero xn xn) xn) eq
    have perm := bose_line ξn fi fj fk fa fb fc m
    have out := perm.map (fun z => x*(ξ+z))
    simpa only [List.map_cons,List.map_nil,← pi,← qj,← rk,← ua,← vb,← wc] using out
  · have same {s : K} (fs : Fiber σ t α s) : s=p :=
      Classical.byContradiction (fun h => allSame ⟨s,fs,h⟩)
    rw [same fq,same fr,same fu,same fv,same fw]

end Erdos41.BosePairFibers
#print axioms Erdos41.BosePairFibers.proportional
#print axioms Erdos41.BosePairFibers.fiber_line
#print axioms Erdos41.BosePairFibers.fiber_b3
