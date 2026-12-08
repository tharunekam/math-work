module
prelude
public import ObserverChordPolynomial

@[expose] public section
namespace Erdos132.ObserverGramRows
open Lean.Grind
open Erdos132.ObserverChordPolynomial (dist2)
variable {R : Type u} [Field R]
set_option maxHeartbeats 0

def affineRow (A C m12 m0i m1i m2i v0 v1 v2 vi : R) : R :=
  let T := A+C-m12
  let G := 4*A*C-T^2
  let U := A+v0-v1
  let V := C+v0-v2
  let W := A+m0i-m1i
  let Z := C+m0i-m2i
  G*(vi-v0-m0i) + (2*C*W-T*Z)*U + (2*A*Z-T*W)*V

def normRow (A C m12 v0 v1 v2 : R) : R :=
  let T := A+C-m12
  let G := 4*A*C-T^2
  let U := A+v0-v1
  let V := C+v0-v2
  C*U^2 - T*U*V + A*V^2 - G*v0

private theorem affine_scale (A C d e f g u v w z k : R) :
    affineRow (A*k) (C*k) (d*k) (e*k) (f*k) (g*k) (u*k) (v*k) (w*k) (z*k) =
      affineRow A C d e f g u v w z * k^3 := by
  unfold affineRow
  grind only

private theorem norm_scale (A C d u v w k : R) :
    normRow (A*k) (C*k) (d*k) (u*k) (v*k) (w*k) = normRow A C d u v w * k^3 := by
  unfold normRow
  grind only

private def rel (o p : R × R) : R × R := (p.1-o.1,p.2-o.2)
private def len2 (a : R × R) : R := a.1^2+a.2^2
private def dot (a b : R × R) : R := a.1*b.1+a.2*b.2

private theorem symmetric (a b : R × R) : dist2 a b = dist2 b a := by
  unfold dist2
  grind only

private theorem length_at (o p : R × R) : dist2 o p = len2 (rel o p) := by
  unfold dist2 len2 rel
  grind only

private theorem polar (o a b : R × R) :
    dist2 o a+dist2 o b-dist2 a b = 2*dot (rel o a) (rel o b) := by
  unfold dist2 dot rel
  grind only

private theorem negative_polar (o i p : R × R) :
    dist2 i p-dist2 o p-dist2 o i = -(2*dot (rel o i) (rel o p)) := by
  unfold dist2 dot rel
  grind only

private theorem linear_identity (a b i p : R × R) :
    (4*len2 a*len2 b-(2*dot a b)^2)*(-(2*dot i p))+
    (2*len2 b*(2*dot a i)-(2*dot a b)*(2*dot b i))*(2*dot a p)+
    (2*len2 a*(2*dot b i)-(2*dot a b)*(2*dot a i))*(2*dot b p)=0 := by
  unfold len2 dot
  grind only

private theorem norm_identity (a b p : R × R) :
    len2 b*(2*dot a p)^2-(2*dot a b)*(2*dot a p)*(2*dot b p)+
    len2 a*(2*dot b p)^2-(4*len2 a*len2 b-(2*dot a b)^2)*len2 p=0 := by
  unfold len2 dot
  grind only

private theorem physical_affine (o a b i p : R × R) :
    affineRow (dist2 o a) (dist2 o b) (dist2 a b) (dist2 o i) (dist2 a i)
      (dist2 b i) (dist2 p o) (dist2 p a) (dist2 p b) (dist2 p i) = 0 := by
  unfold affineRow
  rw [symmetric p o,symmetric p a,symmetric p b,symmetric p i,
    polar o a b,polar o a p,polar o b p,polar o a i,polar o b i,
    negative_polar o i p,length_at o a,length_at o b]
  exact linear_identity _ _ _ _

private theorem physical_norm (o a b p : R × R) :
    normRow (dist2 o a) (dist2 o b) (dist2 a b)
      (dist2 p o) (dist2 p a) (dist2 p b)=0 := by
  unfold normRow
  rw [symmetric p o,symmetric p a,symmetric p b,polar o a b,polar o a p,polar o b p,
    length_at o a,length_at o b,length_at o p]
  exact norm_identity _ _ _

theorem source_row (o a b i p : R × R) (s : R) :
    affineRow (dist2 o a / s) (dist2 o b / s) (dist2 a b / s) (dist2 o i / s)
      (dist2 a i / s) (dist2 b i / s) (dist2 p o / s) (dist2 p a / s)
      (dist2 p b / s) (dist2 p i / s) = 0 := by
  simp only [Field.div_eq_mul_inv,affine_scale,physical_affine,Semiring.zero_mul]

theorem norm_row (o a b p : R × R) (s : R) :
    normRow (dist2 o a / s) (dist2 o b / s) (dist2 a b / s)
      (dist2 p o / s) (dist2 p a / s) (dist2 p b / s) = 0 := by
  simp only [Field.div_eq_mul_inv,norm_scale,physical_norm,Semiring.zero_mul]

end Erdos132.ObserverGramRows
#print axioms Erdos132.ObserverGramRows.source_row
#print axioms Erdos132.ObserverGramRows.norm_row
