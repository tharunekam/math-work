module
prelude
public import MomentCurveCubes
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.MomentCurveTripleFibers
open Lean.Grind MomentCurveCubes
variable {K : Type} [Field K]

private theorem cancel {x y d : K} (hd : d≠0) (h : d*x=d*y) : x=y := by
  have eq : d*(x-y)=0 := by grind only
  have z := (Field.of_mul_eq_zero eq).resolve_left hd
  grind only

private theorem eq_of_product {a b c : K} (eq : (a-b)*(a-c)=0) : a=b ∨ a=c := by
  rcases Field.of_mul_eq_zero eq with h|h
  · exact Or.inl (by grind only)
  · exact Or.inr (by grind only)

private theorem pair_perm (h2 : (2:K)≠0) {a b u v : K}
    (e : a+b=u+v) (f : a^2+b^2=u^2+v^2) : [a,b].Perm [u,v] := by
  have two : (2:K)*(a*b)=2*(u*v) := by
    have h := congrArg (fun t : K => t^2) e
    grind only
  have prod := cancel h2 two
  have zero : (a-u)*(a-v)=0 := by grind only
  rcases eq_of_product zero with au|av
  · subst u
    have bv : b=v := by grind only
    subst v
    exact .refl _
  · subst v
    have bu : b=u := by grind only
    subst u
    exact .swap _ _ _

private theorem newton (a b c : K) :
    3*(a*b*c)=(a^3+b^3+c^3)-(a+b+c)*(a^2+b^2+c^2)
      +(a*b+a*c+b*c)*(a+b+c) := by grind only

private theorem expand_roots (x a b c : K) :
    (x-a)*(x-b)*(x-c)=x^3-(a+b+c)*x^2+(a*b+a*c+b*c)*x-a*b*c := by grind only

/-- Three power sums recover the unordered parameter triple, with repetitions. -/
theorem power_sum_permutation (h2 : (2:K)≠0) (h3 : (3:K)≠0) {a b c u v w : K}
    (e : a+b+c=u+v+w) (f : a^2+b^2+c^2=u^2+v^2+w^2)
    (g : a^3+b^3+c^3=u^3+v^3+w^3) : [a,b,c].Perm [u,v,w] := by
  have two : (2:K)*(a*b+a*c+b*c)=2*(u*v+u*w+v*w) := by
    have h := congrArg (fun t : K => t^2) e
    grind only
  have es := cancel h2 two
  have three : (3:K)*(a*b*c)=3*(u*v*w) := by rw [newton, e, f, g, es, ← newton]
  have et := cancel h3 three
  have zero : (a-u)*(a-v)*(a-w)=0 := by
    rw [expand_roots, ← e, ← es, ← et, ← expand_roots]
    grind only
  rcases Field.of_mul_eq_zero zero with h|h
  · rcases eq_of_product h with au|av
    · subst u
      have pr := pair_perm h2 (show b+c=v+w by grind only)
        (show b^2+c^2=v^2+w^2 by grind only)
      exact pr.cons a
    · subst v
      have pr := pair_perm h2 (show b+c=u+w by grind only)
        (show b^2+c^2=u^2+w^2 by grind only)
      exact (pr.cons a).trans (.swap _ _ _)
  · have aw : a=w := by grind only
    subst w
    have pr := pair_perm h2 (show b+c=u+v by grind only)
      (show b^2+c^2=u^2+v^2 by grind only)
    exact ((pr.cons a).trans (.swap _ _ _)).trans ((List.Perm.swap _ _ []).cons u)

abbrev Point (K : Type) := K × K × K

def OnGraph (L C : K) (p : Point K) : Prop :=
  p.2.1=p.1^2-L*p.1+C ∧ 2*p.2.2=2*p.1^3-3*L*p.1^2+3*C*p.1

private def encode (L C s : K) : Point K :=
  (s,s^2-L*s+C,(2:K)⁻¹*(2*s^3-3*L*s^2+3*C*s))

private theorem recover (h2 : (2:K)≠0) {L C : K} {p : Point K} (hp : OnGraph L C p) :
    encode L C p.1=p := by
  obtain ⟨s,y,z⟩ := p
  obtain ⟨hy,hz⟩ := hp
  change y=s^2-L*s+C at hy
  change 2*z=2*s^3-3*L*s^2+3*C*s at hz
  change (s,s^2-L*s+C,(2:K)⁻¹*(2*s^3-3*L*s^2+3*C*s))=(s,y,z)
  rw [←hy,←hz]
  have hinv := Field.inv_mul_cancel h2
  have : (2:K)⁻¹*(2*z)=z := by grind only
  rw [this]

private theorem quad_total {L C : K} {p q r : Point K}
    (hp : OnGraph L C p) (hq : OnGraph L C q) (hr : OnGraph L C r) :
    p.2.1+q.2.1+r.2.1=(p.1^2+q.1^2+r.1^2)-L*(p.1+q.1+r.1)+3*C := by
  rw [hp.1,hq.1,hr.1]
  grind only

private theorem cubic_total {L C : K} {p q r : Point K}
    (hp : OnGraph L C p) (hq : OnGraph L C q) (hr : OnGraph L C r) :
    2*(p.2.2+q.2.2+r.2.2)=2*(p.1^3+q.1^3+r.1^3)
       -3*L*(p.1^2+q.1^2+r.1^2)+3*C*(p.1+q.1+r.1) := by
  calc
    _ = 2*p.2.2+2*q.2.2+2*r.2.2 := by grind only
    _ = _ := by rw [hp.2,hq.2,hr.2]; grind only

/-- The upper endpoints over a transverse moment shift form a B₃ set in
the additive group of field triples. Inputs and unordered triples allow repetitions. -/
theorem transverse_fiber_b3 (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c : K} (ha : a≠0) {p q r u v w : Point K}
    (hp : Fiber a b c p.1 p.2.1 p.2.2) (hq : Fiber a b c q.1 q.2.1 q.2.2)
    (hr : Fiber a b c r.1 r.2.1 r.2.2) (hu : Fiber a b c u.1 u.2.1 u.2.2)
    (hv : Fiber a b c v.1 v.2.1 v.2.2) (hw : Fiber a b c w.1 w.2.1 w.2.2)
    (xs : p.1+q.1+r.1=u.1+v.1+w.1)
    (ys : p.2.1+q.2.1+r.2.1=u.2.1+v.2.1+w.2.1)
    (zs : p.2.2+q.2.2+r.2.2=u.2.2+v.2.2+w.2.2) :
    [p,q,r].Perm [u,v,w] := by
  obtain ⟨L,C,H⟩ := transverse_graph h3 ha b c
  have gp : OnGraph L C p := H hp
  have gq : OnGraph L C q := H hq
  have gr : OnGraph L C r := H hr
  have gu : OnGraph L C u := H hu
  have gv : OnGraph L C v := H hv
  have gw : OnGraph L C w := H hw
  have yy := quad_total gp gq gr
  have vv := quad_total gu gv gw
  rw [ys,xs] at yy
  have sq : p.1^2+q.1^2+r.1^2=u.1^2+v.1^2+w.1^2 := by grind only
  have zz := cubic_total gp gq gr
  have ww := cubic_total gu gv gw
  rw [zs,xs,sq] at zz
  have scaled : (2:K)*(p.1^3+q.1^3+r.1^3)=2*(u.1^3+v.1^3+w.1^3) := by grind only
  have perm := power_sum_permutation h2 h3 xs sq (cancel h2 scaled)
  have lifted := perm.map (encode L C)
  simpa only [List.map_cons,List.map_nil,recover h2 gp,recover h2 gq,recover h2 gr,
    recover h2 gu,recover h2 gv,recover h2 gw] using lifted

end Erdos41.MomentCurveTripleFibers
#print axioms Erdos41.MomentCurveTripleFibers.power_sum_permutation
#print axioms Erdos41.MomentCurveTripleFibers.transverse_fiber_b3
