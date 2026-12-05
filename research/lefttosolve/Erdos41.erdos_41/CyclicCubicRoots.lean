module
prelude
public import Init.Grind
public import Init.RCases
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.CyclicCubicRoots
open Lean.Grind
variable {K : Type} [Field K]

/-- Algebraic interface of an order-dividing-three field automorphism.
For the finite cubic extension the map is the q-power Frobenius. -/
structure Cycle (K : Type) [Field K] where
  map : K → K
  zero : map 0=0
  one : map 1=1
  add : ∀ x y, map (x+y)=map x+map y
  sub : ∀ x y, map (x-y)=map x-map y
  mul : ∀ x y, map (x*y)=map x*map y
  inv : ∀ x, map x⁻¹=(map x)⁻¹
  third : ∀ x, map (map (map x))=x

def Fixed (σ : Cycle K) (x : K) : Prop := σ.map x=x

theorem fixed_add {σ : Cycle K} {x y : K} (xF : Fixed σ x) (yF : Fixed σ y) :
    Fixed σ (x+y) := (σ.add x y).trans (by rw [xF,yF])
theorem fixed_sub {σ : Cycle K} {x y : K} (xF : Fixed σ x) (yF : Fixed σ y) :
    Fixed σ (x-y) := (σ.sub x y).trans (by rw [xF,yF])
theorem fixed_mul {σ : Cycle K} {x y : K} (xF : Fixed σ x) (yF : Fixed σ y) :
    Fixed σ (x*y) := (σ.mul x y).trans (by rw [xF,yF])
theorem fixed_inv {σ : Cycle K} {x : K} (xF : Fixed σ x) : Fixed σ x⁻¹ :=
  (σ.inv x).trans (by rw [xF])

theorem cancel_left {x y d : K} (hd : d≠0) (h : d*x=d*y) : x=y := by
  have eq : d*(x-y)=0 := by grind only
  have z := (Field.of_mul_eq_zero eq).resolve_left hd
  grind only

private theorem divided_difference {a b c x y : K} (xy : x≠y)
    (hx : a*x*x+b*x+c=0) (hy : a*y*y+b*y+c=0) : a*(x+y)+b=0 := by
  have z : (x-y)*(a*(x+y)+b)=0 := by grind only
  rcases Field.of_mul_eq_zero z with l|r
  · exfalso; exact xy (by grind only)
  · exact r

/-- A nonfixed element does not satisfy a nonzero scalar quadratic. -/
theorem no_quadratic {σ : Cycle K} {t a b c : K} (tn : ¬Fixed σ t)
    (af : Fixed σ a) (bf : Fixed σ b) (cf : Fixed σ c)
    (root : a*t*t+b*t+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  change σ.map a=a at af
  change σ.map b=b at bf
  change σ.map c=c at cf
  have mapRoot {x : K} (hx : a*x*x+b*x+c=0) :
      a*(σ.map x)*(σ.map x)+b*(σ.map x)+c=0 := by
    have eq := congrArg σ.map hx
    simpa only [σ.add,σ.mul,σ.zero,af,bf,cf] using eq
  have r1 := mapRoot root
  have r2 := mapRoot r1
  have n1 : t≠σ.map t := fun h => tn h.symm
  have n2 : t≠σ.map (σ.map t) := by
    intro h
    apply tn
    exact (congrArg σ.map h).trans (σ.third t)
  have n12 : σ.map t≠σ.map (σ.map t) := by
    intro h
    apply n2
    exact ((congrArg σ.map h).trans (σ.third t)).symm
  have e1 := divided_difference n1 root r1
  have e2 := divided_difference n2 root r2
  have prod : a*(σ.map t-σ.map (σ.map t))=0 := by grind only
  have az : a=0 := by
    rcases Field.of_mul_eq_zero prod with h|h
    · exact h
    · exfalso; exact n12 (by grind only)
  exact ⟨az,by grind only,by grind only⟩

private theorem roots2 {a b u v : K} (e : a+b=u+v) (f : a*b=u*v) :
    [a,b].Perm [u,v] := by
  have zero : (a-u)*(a-v)=0 := by grind only
  rcases Field.of_mul_eq_zero zero with h|h
  · have au : a=u := by grind only
    subst u
    have bv : b=v := by grind only
    subst v
    exact .refl _
  · have av : a=v := by grind only
    subst v
    have bu : b=u := by grind only
    subst u
    exact .swap _ _ _

private theorem factor3 (x a b c : K) :
    (x-a)*(x-b)*(x-c)=x^3-(a+b+c)*x^2+(a*b+a*c+b*c)*x-a*b*c := by grind only

/-- Equality of the three elementary symmetric functions gives permutation
of the three entries in every characteristic, including two and three. -/
theorem symmetric_perm {a b c u v w : K} (h1 : a+b+c=u+v+w)
    (h2 : a*b+a*c+b*c=u*v+u*w+v*w) (h3 : a*b*c=u*v*w) :
    [a,b,c].Perm [u,v,w] := by
  have zero : (a-u)*(a-v)*(a-w)=0 := by
    rw [factor3,← h1,← h2,← h3,← factor3]
    grind only
  rcases Field.of_mul_eq_zero zero with z|z
  · rcases Field.of_mul_eq_zero z with z|z
    · have au : a=u := by grind only
      subst u
      have ps : b+c=v+w := by grind only
      have diff := congrArg (fun t : K => a*t) ps
      have pp : b*c=v*w := by grind only
      exact (roots2 ps pp).cons a
    · have av : a=v := by grind only
      subst v
      have ps : b+c=u+w := by grind only
      have diff := congrArg (fun t : K => a*t) ps
      have pp : b*c=u*w := by grind only
      exact ((roots2 ps pp).cons a).trans (.swap _ _ _)
  · have aw : a=w := by grind only
    subst w
    have ps : b+c=u+v := by grind only
    have diff := congrArg (fun t : K => a*t) ps
    have pp : b*c=u*v := by grind only
    exact (((roots2 ps pp).cons a).trans (.swap _ _ _)).trans ((List.Perm.swap _ _ []).cons u)

/-- The multiplicative Bose line based at a nonfixed element is B₃. -/
theorem bose_line {σ : Cycle K} {t a b c u v w : K} (tn : ¬Fixed σ t)
    (af : Fixed σ a) (bf : Fixed σ b) (cf : Fixed σ c)
    (uf : Fixed σ u) (vf : Fixed σ v) (wf : Fixed σ w)
    (eq : (t+a)*(t+b)*(t+c)=(t+u)*(t+v)*(t+w)) : [a,b,c].Perm [u,v,w] := by
  have f1 := fixed_sub (fixed_add (fixed_add af bf) cf) (fixed_add (fixed_add uf vf) wf)
  have f2 := fixed_sub (fixed_add (fixed_add (fixed_mul af bf) (fixed_mul af cf)) (fixed_mul bf cf))
    (fixed_add (fixed_add (fixed_mul uf vf) (fixed_mul uf wf)) (fixed_mul vf wf))
  have f3 := fixed_sub (fixed_mul (fixed_mul af bf) cf) (fixed_mul (fixed_mul uf vf) wf)
  have root : (a+b+c-(u+v+w))*t*t+(a*b+a*c+b*c-(u*v+u*w+v*w))*t+(a*b*c-u*v*w)=0 := by
    grind only
  obtain ⟨h1,h2,h3⟩ := no_quadratic tn f1 f2 f3 root
  apply symmetric_perm <;> grind only

end Erdos41.CyclicCubicRoots
#print axioms Erdos41.CyclicCubicRoots.no_quadratic
#print axioms Erdos41.CyclicCubicRoots.symmetric_perm
#print axioms Erdos41.CyclicCubicRoots.bose_line
