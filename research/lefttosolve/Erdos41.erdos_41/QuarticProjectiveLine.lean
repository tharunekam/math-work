module
prelude
public import QuarticSingerPolynomials
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.QuarticProjectiveLine
open Lean.Grind Erdos41.QuarticSingerCoset Erdos41.QuarticSingerPolynomials
variable {K : Type} [Field K] {σ : Cycle K}

abbrev Point (σ : Cycle K) := Option {k : K // Fixed σ k}

def u : Point σ → K
  | none => 0
  | some _ => 1

def v : Point σ → K
  | none => 1
  | some a => a.val

def evaluate (p : Point σ) (x y : K) : K := u p*x+v p*y

private theorem uf (p : Point σ) : σ.map (u p)=u p := by
  cases p with | none => exact σ.zero | some x => exact σ.one
private theorem vf (p : Point σ) : σ.map (v p)=v p := by
  cases p with | none => exact σ.one | some x => exact x.property

private theorem root_iff (p q : Point σ) :
    evaluate q (0-v p) (u p)=0 ↔ p=q := by
  cases p with
  | none =>
    cases q with
    | none => constructor <;> intro h
              · rfl
              · unfold evaluate u v; grind only
    | some b =>
      constructor
      · intro h
        exfalso
        apply (Field.zero_ne_one (α:=K))
        unfold evaluate u v at h
        grind only
      · intro h
        cases h
  | some a =>
    cases q with
    | none =>
      constructor
      · intro h
        exfalso
        apply (Field.zero_ne_one (α:=K))
        unfold evaluate u v at h
        grind only
      · intro h
        cases h
    | some b =>
      constructor
      · intro h
        have eq : a.val=b.val := by unfold evaluate u v at h; grind only
        exact congrArg some (Subtype.ext eq)
      · intro h
        cases h
        unfold evaluate u v
        grind only

theorem factor_nonzero (tq : ¬Quadratic σ t) (p : Point σ) :
    evaluate p t 1≠0 := by
  cases p with
  | none => intro h; apply (Field.zero_ne_one (α:=K)); unfold evaluate u v at h; grind only
  | some a =>
    intro e
    unfold evaluate u v at e
    have eq : t+a.val=0 := by grind only
    have h := congrArg σ.map eq
    rw [σ.add,σ.zero,a.property] at h
    have tf : σ.map t=t := by grind only
    apply tq
    change σ.map (σ.map t)=t
    rw [tf,tf]

private theorem lift1 {t k : K} (tq : ¬Quadratic σ t) (kf : Fixed σ k)
    (p u₁ : Point σ)
    (h : evaluate p t 1=k*(evaluate u₁ t 1)) (X Y : K) :
    evaluate p X Y=k*(evaluate u₁ X Y) := by
  change σ.map k=k at kf
  let c₀ := (v p)-k*(v u₁)
  have f0 : Fixed σ c₀ := by
    unfold Fixed c₀
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  let c₁ := (u p)-k*(u u₁)
  have f1 : Fixed σ c₁ := by
    unfold Fixed c₁
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  have e : 0*t*t*t+0*t*t+c₁*t+c₀=0 := by
    unfold evaluate at h
    unfold c₀ c₁
    grind only
  obtain ⟨_,_,z1,z0⟩ := no_cubic tq σ.zero σ.zero f1 f0 e
  unfold c₀ at z0
  unfold c₁ at z1
  unfold evaluate
  grind only

private theorem lift2 {t k : K} (tq : ¬Quadratic σ t) (kf : Fixed σ k)
    (p q u₁ v₁ : Point σ)
    (h : evaluate p t 1*evaluate q t 1=k*(evaluate u₁ t 1*evaluate v₁ t 1)) (X Y : K) :
    evaluate p X Y*evaluate q X Y=k*(evaluate u₁ X Y*evaluate v₁ X Y) := by
  change σ.map k=k at kf
  let c₀ := (v p*v q)-k*(v u₁*v v₁)
  have f0 : Fixed σ c₀ := by
    unfold Fixed c₀
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  let c₁ := (u p*v q+v p*u q)-k*(u u₁*v v₁+v u₁*u v₁)
  have f1 : Fixed σ c₁ := by
    unfold Fixed c₁
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  let c₂ := (u p*u q)-k*(u u₁*u v₁)
  have f2 : Fixed σ c₂ := by
    unfold Fixed c₂
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  have e : 0*t*t*t+c₂*t*t+c₁*t+c₀=0 := by
    unfold evaluate at h
    unfold c₀ c₁ c₂
    grind only
  obtain ⟨_,z2,z1,z0⟩ := no_cubic tq σ.zero f2 f1 f0 e
  unfold c₀ at z0
  unfold c₁ at z1
  unfold c₂ at z2
  unfold evaluate
  grind only

private theorem lift3 {t k : K} (tq : ¬Quadratic σ t) (kf : Fixed σ k)
    (p q r u₁ v₁ w₁ : Point σ)
    (h : evaluate p t 1*evaluate q t 1*evaluate r t 1=k*(evaluate u₁ t 1*evaluate v₁ t 1*evaluate w₁ t 1)) (X Y : K) :
    evaluate p X Y*evaluate q X Y*evaluate r X Y=k*(evaluate u₁ X Y*evaluate v₁ X Y*evaluate w₁ X Y) := by
  change σ.map k=k at kf
  let c₀ := (v p*v q*v r)-k*(v u₁*v v₁*v w₁)
  have f0 : Fixed σ c₀ := by
    unfold Fixed c₀
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  let c₁ := (u p*v q*v r+v p*u q*v r+v p*v q*u r)-k*(u u₁*v v₁*v w₁+v u₁*u v₁*v w₁+v u₁*v v₁*u w₁)
  have f1 : Fixed σ c₁ := by
    unfold Fixed c₁
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  let c₂ := (u p*u q*v r+u p*v q*u r+v p*u q*u r)-k*(u u₁*u v₁*v w₁+u u₁*v v₁*u w₁+v u₁*u v₁*u w₁)
  have f2 : Fixed σ c₂ := by
    unfold Fixed c₂
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  let c₃ := (u p*u q*u r)-k*(u u₁*u v₁*u w₁)
  have f3 : Fixed σ c₃ := by
    unfold Fixed c₃
    simp only [σ.sub,σ.add,σ.mul,uf,vf,kf]
  have e : c₃*t*t*t+c₂*t*t+c₁*t+c₀=0 := by
    unfold evaluate at h
    unfold c₀ c₁ c₂ c₃
    grind only
  obtain ⟨z3,z2,z1,z0⟩ := no_cubic tq f3 f2 f1 f0 e
  unfold c₀ at z0
  unfold c₁ at z1
  unfold c₂ at z2
  unfold c₃ at z3
  unfold evaluate
  grind only

private theorem cancel_left {u x y : K} (uz : u≠0) (e : u*x=u*y) : x=y := by
  have h : u*(x-y)=0 := by grind only
  have z := (Field.of_mul_eq_zero h).resolve_left uz
  grind only

private theorem match1 {t k : K} (tq : ¬Quadratic σ t) (kf : Fixed σ k) (kn : k≠0)
    {p a : Point σ} (h : evaluate p t 1=k*evaluate a t 1) : p=a := by
  have e := lift1 tq kf p a h (0-v p) (u p)
  rw [(root_iff p p).mpr rfl] at e
  exact (root_iff p a).mp ((Field.of_mul_eq_zero e.symm).resolve_left kn)

private theorem pair_perm {t k : K} (tq : ¬Quadratic σ t) (kf : Fixed σ k) (kn : k≠0)
    {p q a b : Point σ}
    (h : evaluate p t 1*evaluate q t 1=k*(evaluate a t 1*evaluate b t 1)) :
    [p,q].Perm [a,b] := by
  have e := lift2 tq kf p q a b h (0-v p) (u p)
  have ez : k*(evaluate a (0-v p) (u p)*evaluate b (0-v p) (u p))=0 := by
    rw [(root_iff p p).mpr rfl] at e
    grind only
  have z := (Field.of_mul_eq_zero ez).resolve_left kn
  rcases Field.of_mul_eq_zero z with z|z
  · have eq := (root_iff p a).mp z
    subst a
    have rem : evaluate q t 1=k*evaluate b t 1 := by
      apply cancel_left (factor_nonzero tq p)
      grind only
    have qb := match1 tq kf kn rem
    subst b
    exact .refl _
  · have eq := (root_iff p b).mp z
    subst b
    have rem : evaluate q t 1=k*evaluate a t 1 := by
      apply cancel_left (factor_nonzero tq p)
      grind only
    have qa := match1 tq kf kn rem
    subst a
    exact .swap _ _ _

/-- The projective line generated by a quartic parameter is B₃ in the
multiplicative group modulo its nonzero fixed scalars. The point at
infinity is included, and repeated entries are permitted. -/
theorem projective_b3 {t k : K} (tq : ¬Quadratic σ t) (kf : Fixed σ k) (kn : k≠0)
    {p q r a b c : Point σ}
    (h : evaluate p t 1*evaluate q t 1*evaluate r t 1=
      k*(evaluate a t 1*evaluate b t 1*evaluate c t 1)) : [p,q,r].Perm [a,b,c] := by
  have e := lift3 tq kf p q r a b c h (0-v p) (u p)
  have ez : k*(evaluate a (0-v p) (u p)*evaluate b (0-v p) (u p)*evaluate c (0-v p) (u p))=0 := by
    rw [(root_iff p p).mpr rfl] at e
    grind only
  have z := (Field.of_mul_eq_zero ez).resolve_left kn
  rcases Field.of_mul_eq_zero z with z|z
  · rcases Field.of_mul_eq_zero z with z|z
    · have eq := (root_iff p a).mp z
      subst a
      have rem : evaluate q t 1*evaluate r t 1=k*(evaluate b t 1*evaluate c t 1) := by
        apply cancel_left (factor_nonzero tq p)
        grind only
      exact (pair_perm tq kf kn rem).cons p
    · have eq := (root_iff p b).mp z
      subst b
      have rem : evaluate q t 1*evaluate r t 1=k*(evaluate a t 1*evaluate c t 1) := by
        apply cancel_left (factor_nonzero tq p)
        grind only
      exact ((pair_perm tq kf kn rem).cons p).trans (.swap _ _ _)
  · have eq := (root_iff p c).mp z
    subst c
    have rem : evaluate q t 1*evaluate r t 1=k*(evaluate a t 1*evaluate b t 1) := by
      apply cancel_left (factor_nonzero tq p)
      grind only
    exact (((pair_perm tq kf kn rem).cons p).trans (.swap _ _ _)).trans ((List.Perm.swap _ _ []).cons a)

end Erdos41.QuarticProjectiveLine
#print axioms Erdos41.QuarticProjectiveLine.projective_b3
