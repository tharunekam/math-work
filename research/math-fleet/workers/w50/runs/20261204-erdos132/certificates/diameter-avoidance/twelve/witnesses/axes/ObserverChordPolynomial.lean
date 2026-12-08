module
prelude
public import Init

@[expose] public section
namespace Erdos132.ObserverChordPolynomial
open Lean.Grind

variable {R : Type u} [Field R] [IsCharP R 0]

def dist2 (a b : R × R) : R :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

def mixed (a b u v : R × R) : R :=
  dist2 a v + dist2 b u - dist2 a u - dist2 b v

omit [IsCharP R 0] in
private theorem directions (x y a b u v : R)
    (observer : x ≠ 0 ∨ y ≠ 0) (chord : a ≠ 0 ∨ b ≠ 0)
    (perpendicular : x*a+y*b=0) :
    x*u+y*v=0 ↔ a*v-b*u=0 := by
  constructor
  · intro h
    rcases observer with hx | hy
    · have vanish : x*(a*v-b*u)=0 := calc
        _ = v*(x*a+y*b)-b*(x*u+y*v) := by grind
        _ = 0 := by rw [perpendicular,h]; grind
      exact (Field.of_mul_eq_zero vanish).resolve_left hx
    · have vanish : y*(a*v-b*u)=0 := calc
        _ = a*(x*u+y*v)-u*(x*a+y*b) := by grind
        _ = 0 := by rw [perpendicular,h]; grind
      exact (Field.of_mul_eq_zero vanish).resolve_left hy
  · intro h
    rcases chord with ha | hb
    · have vanish : a*(x*u+y*v)=0 := calc
        _ = u*(x*a+y*b)+y*(a*v-b*u) := by grind
        _ = 0 := by rw [perpendicular,h]; grind
      exact (Field.of_mul_eq_zero vanish).resolve_left ha
    · have vanish : b*(x*u+y*v)=0 := calc
        _ = v*(x*a+y*b)-x*(a*v-b*u) := by grind
        _ = 0 := by rw [perpendicular,h]; grind
      exact (Field.of_mul_eq_zero vanish).resolve_left hb

private theorem coords_ne (p q : R × R) (h : p ≠ q) :
    p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by
  by_cases hx : p.1 = q.1
  · right
    intro hy
    apply h
    exact Prod.ext hx (by grind)
  · left
    grind

private theorem linear (o z a b : R × R) (same : dist2 o a = dist2 o b) :
    dist2 z a = dist2 z b ↔ (z.1-o.1)*(b.1-a.1)+(z.2-o.2)*(b.2-a.2)=0 := by
  have delta : dist2 z a - dist2 z b - (dist2 o a - dist2 o b) =
      2*((z.1-o.1)*(b.1-a.1)+(z.2-o.2)*(b.2-a.2)) := by
    unfold dist2
    grind
  rw [same] at delta
  grind

omit [IsCharP R 0] in
private theorem gram (a b u v : R × R) :
    4*dist2 a b*dist2 u v - (mixed a b u v)^2 =
      4*((b.1-a.1)*(v.2-u.2)-(b.2-a.2)*(v.1-u.1))^2 := by
  have coords (p q : R × R) : dist2 p q=(q.1-p.1)^2+(q.2-p.2)^2 := by
    unfold dist2
    grind
  have dot : mixed a b u v=2*((b.1-a.1)*(v.1-u.1)+(b.2-a.2)*(v.2-u.2)) := by
    unfold mixed dist2
    grind
  have identity (x y s t : R) :
      4*(x^2+y^2)*(s^2+t^2)-(2*(x*s+y*t))^2=4*(x*t-y*s)^2 := by grind
  rw [coords a b,coords u v,dot]
  exact identity _ _ _ _

/-- On a circle, a noncentral observer equidistant from a distinct anchor pair
is equidistant from a second pair if and only if their measured Gram determinant vanishes. -/
theorem equidistant_iff (o z a b u v : R × R) (noncentral : z ≠ o) (distinct : b ≠ a)
    (ab : dist2 o a = dist2 o b) (uv : dist2 o u = dist2 o v)
    (same : dist2 z a = dist2 z b) :
    dist2 z u = dist2 z v ↔ (mixed a b u v)^2 = 4*dist2 a b*dist2 u v := by
  have polar := (linear o z a b ab).mp same
  have determinant := gram a b u v
  have criterion := directions _ _ _ _ (v.1-u.1) (v.2-u.2)
    (coords_ne z o noncentral) (coords_ne b a distinct) polar
  rw [linear o z u v uv,criterion]
  generalize (b.1-a.1)*(v.2-u.2)-(b.2-a.2)*(v.1-u.1) = d at determinant ⊢
  generalize mixed a b u v = m at determinant ⊢
  generalize 4*dist2 a b*dist2 u v = g at determinant ⊢
  grind

/-- Coordinate transport for a squared distance admitting an injective two-coordinate
description. This interface uses only the squared distances in its conclusion. -/
theorem measured_iff {S : Type v} (coordinate : S → Fin 2 → R) (d : S → S → R)
    (extensional : ∀ p q, (∀ i, coordinate p i = coordinate q i) → p = q)
    (formula : ∀ p q, d p q =
      (coordinate p 0 - coordinate q 0)^2 + (coordinate p 1 - coordinate q 1)^2)
    (o z a b u v : S) (noncentral : z ≠ o) (distinct : b ≠ a)
    (ab : d o a = d o b) (uv : d o u = d o v) (same : d z a = d z b) :
    d z u = d z v ↔ (d a v+d b u-d a u-d b v)^2 = 4*d a b*d u v := by
  let xy (p : S) : R × R := (coordinate p 0,coordinate p 1)
  have faithful {p q : S} (h : xy p = xy q) : p = q := by
    apply extensional p q
    intro i
    refine Fin.cases (congrArg Prod.fst h) (fun j => ?_) i
    have one : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact congrArg Prod.snd h
  have measured (p q : S) : dist2 (xy p) (xy q) = d p q := (formula p q).symm
  have eqv := equidistant_iff (xy o) (xy z) (xy a) (xy b) (xy u) (xy v)
    (fun h => noncentral (faithful h)) (fun h => distinct (faithful h))
    (by simpa only [measured] using ab) (by simpa only [measured] using uv)
    (by simpa only [measured] using same)
  simpa only [mixed,measured] using eqv

end Erdos132.ObserverChordPolynomial

#print axioms Erdos132.ObserverChordPolynomial.equidistant_iff

#print axioms Erdos132.ObserverChordPolynomial.measured_iff
