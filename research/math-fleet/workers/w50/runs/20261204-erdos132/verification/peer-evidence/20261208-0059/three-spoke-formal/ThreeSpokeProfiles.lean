import ThreeSpokeAlgebra
import Mathlib

namespace Erdos132.ThreeSpokeProfiles
open Erdos132.PlanarGram Erdos132.ThreeSpokeAlgebra

inductive Shape | equilateral | narrow | wide deriving DecidableEq, Repr
def Shape.r : Shape→ℤ | .wide => 3 | _ => 1
def Shape.s (h : Shape) : ℤ := h.r
def Shape.third : Shape→ℤ | .narrow => 3 | _ => 1
def Shape.g (h : Shape) := h.r+h.s-h.third
def Shape.D (h : Shape) := 4*h.r*h.s-h.g^2
def Shape.N (h : Shape) := h.r*h.s*(h.r+h.s-h.g)

theorem det_pos (h : Shape) : 0<h.D := by cases h <;> decide

/-- Small univariate integer expressions used unchanged by both the real
implication and the discrete coefficient verifier. -/
inductive E
  | num (n : ℤ)
  | indet
  | sum (a b : E)
  | diff (a b : E)
  | prod (a b : E)
  deriving DecidableEq, Repr

instance : Add E := ⟨.sum⟩
instance : Sub E := ⟨.diff⟩
instance : Mul E := ⟨.prod⟩
instance (n : ℕ) : OfNat E n := ⟨.num (n:ℤ)⟩

def E.sq (a : E) := a*a
def E.atReal (t : ℝ) : E→ℝ
  | .num k => k
  | .indet => t
  | .sum a b => a.atReal t+b.atReal t
  | .diff a b => a.atReal t-b.atReal t
  | .prod a b => a.atReal t*b.atReal t

@[simp] theorem E.val_num (t : ℝ) (z : ℤ) : (E.num z).atReal t=(z:ℝ) := rfl
@[simp] theorem E.val_add (t : ℝ) (a b : E) : (a+b).atReal t=a.atReal t+b.atReal t := rfl
@[simp] theorem E.val_sub (t : ℝ) (a b : E) : (a-b).atReal t=a.atReal t-b.atReal t := rfl
@[simp] theorem E.val_mul (t : ℝ) (a b : E) : (a*b).atReal t=a.atReal t*b.atReal t := rfl
@[simp] theorem E.val_sq (t : ℝ) (a : E) : a.sq.atReal t=(a.atReal t)^2 := by
  simp [E.sq,pow_two]

abbrev Code := Fin 3 × Fin 3 × Fin 3

def offset (i : Fin 3) : E := if i=0 then 0 else if i=1 then 1 else .indet
def U (p : Code) := offset p.1-offset p.2.1
def V (p : Code) := offset p.1-offset p.2.2
def form (h : Shape) (a b : E) :=
  (E.num h.s)*a.sq-(E.num h.g)*a*b+(E.num h.r)*b.sq
def L (h : Shape) (p : Code) :=
  (E.num (2*h.r*h.s-h.g*h.s))*U p+(E.num (2*h.r*h.s-h.g*h.r))*V p-
    (E.num h.D)*offset p.1
def Q (h : Shape) (p : Code) := form h (U p) (V p)
def sep (h : Shape) (p q : Code) := form h (U p-U q) (V p-V q)

structure Spokes (o b c x : Plane) (l B t : ℝ) (p : Code) : Prop where
  first : sqDist x o=l+B*(offset p.1).atReal t
  second : sqDist x b=l+B*(offset p.2.1).atReal t
  third : sqDist x c=l+B*(offset p.2.2).atReal t

/-- The three possible nondegenerate child triangles, after the physical
and label permutation normalization. -/
structure ShapeAt (h : Shape) (o b c : Plane) : Prop where
  first : sqDist o b=(h.r:ℝ)
  second : sqDist o c=(h.s:ℝ)
  third : sqDist b c=(h.third:ℝ)

theorem gram_at {h : Shape} {o b c : Plane} (sh : ShapeAt h o b c) :
    dot2 o b c=(h.g:ℝ) := by
  rw [dot2_distance]
  have co : sqDist c o=sqDist o c := by simp only [sqDist,dist_comm c o]
  have cb : sqDist c b=sqDist b c := by simp only [sqDist,dist_comm c b]
  rw [co,cb,sh.first,sh.second,sh.third]
  simp only [Shape.g,Int.cast_sub,Int.cast_add]
  ring

theorem common {h : Shape} {o b c x : Plane} {l B t : ℝ} {p : Code}
    (sh : ShapeAt h o b c) (sp : Spokes o b c x l B t p) :
    (h.D:ℝ)*l = (h.N:ℝ)+B*(L h p).atReal t+B^2*(Q h p).atReal t := by
  have z := common_level o b c x sp.first sp.second sp.third
  dsimp only at z
  rw [sh.first,sh.second,gram_at sh] at z
  simpa only [Shape.D,Shape.N,delta,constantTerm,linear,quadratic,L,Q,form,U,V,
    E.val_add,E.val_sub,E.val_mul,E.val_sq,E.val_num,Int.cast_sub,Int.cast_add,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using z

theorem pair {h : Shape} {o b c x y : Plane} {l B t : ℝ} {p q : Code}
    (sh : ShapeAt h o b c) (px : Spokes o b c x l B t p) (py : Spokes o b c y l B t q) :
    (h.D:ℝ)*sqDist x y=B^2*(sep h p q).atReal t := by
  have z := outsider_pair o b c x y px.first px.second px.third py.first py.second py.third
  dsimp only at z
  rw [sh.first,sh.second,gram_at sh] at z
  simpa only [Shape.D,delta,quadratic,sep,form,U,V,E.val_add,E.val_sub,E.val_mul,
    E.val_sq,E.val_num,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] using z

theorem code_injective {h : Shape} {o b c x y : Plane} {l B t : ℝ} {p : Code}
    (sh : ShapeAt h o b c) (px : Spokes o b c x l B t p) (py : Spokes o b c y l B t p) :
    x=y := by
  have z := pair sh px py
  have rhs : (sep h p p).atReal t=0 := by simp [sep,form]
  rw [rhs,mul_zero] at z
  have good : (0:ℝ)<h.D := by exact_mod_cast det_pos h
  by_contra ne
  exact (mul_pos good (sqDist_pos ne)).ne' z

#print axioms common
#print axioms pair
#print axioms code_injective
end Erdos132.ThreeSpokeProfiles
