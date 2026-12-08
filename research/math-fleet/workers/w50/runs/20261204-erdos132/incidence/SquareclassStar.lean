import Mathlib

namespace W50.SquareclassStar

def Q {K : Type*} [CommRing K] (A B C x y : K) : K :=
  A*x*x+2*B*x*y+C*y*y

def bil {K : Type*} [CommRing K] (A B C x y u v : K) : K :=
  A*x*u+B*(x*v+y*u)+C*y*v

theorem gram2 {K : Type*} [CommRing K] (A B C x y u v : K) :
    Q A B C x y * Q A B C u v - (bil A B C x y u v)^2 =
      (A*C-B^2)*(x*v-y*u)^2 := by
  unfold Q bil
  ring

theorem gram3_scaled {K : Type*} [CommRing K] (A B C x y u v s t : K) :
    4*Q A B C x y*(Q A B C u v*Q A B C s t-(bil A B C u v s t)^2)
    -(2*bil A B C x y u v)^2*Q A B C s t
    -(2*bil A B C x y s t)^2*Q A B C u v
    +2*(2*bil A B C x y u v)*(2*bil A B C x y s t)*bil A B C u v s t=0 := by
  unfold Q bil
  ring

theorem q_add {K : Type*} [CommRing K] (A B C x y u v : K) :
    Q A B C (x+u) (y+v) =
      Q A B C x y+Q A B C u v+2*bil A B C x y u v := by
  unfold Q bil
  ring

theorem q_sub {K : Type*} [CommRing K] (A B C x y u v : K) :
    Q A B C (x-u) (y-v) =
      Q A B C x y+Q A B C u v-2*bil A B C x y u v := by
  unfold Q bil
  ring

/-- A division-free circumcircle identity valid even in a split plane.
The three points p, p+u, p+s are at the same norm from the origin. -/
theorem circle_product {K : Type*} [CommRing K] (A B C x y u v s t : K)
    (hu : Q A B C (x+u) (y+v)=Q A B C x y)
    (hs : Q A B C (x+s) (y+t)=Q A B C x y) :
    Q A B C u v*Q A B C s t*Q A B C (u-s) (v-t) =
      4*Q A B C x y*(A*C-B^2)*(u*t-v*s)^2 := by
  have h1 : 2*bil A B C x y u v = -Q A B C u v := by
    have h := q_add A B C x y u v
    rw [hu] at h
    linear_combination -h
  have h2 : 2*bil A B C x y s t = -Q A B C s t := by
    have h := q_add A B C x y s t
    rw [hs] at h
    linear_combination -h
  have h := gram3_scaled A B C x y u v s t
  rw [h1,h2] at h
  calc
    Q A B C u v*Q A B C s t*Q A B C (u-s) (v-t) =
        4*Q A B C x y*(Q A B C u v*Q A B C s t-(bil A B C u v s t)^2) := by
      rw [q_sub]
      linear_combination -h
    _ = 4*Q A B C x y*(A*C-B^2)*(u*t-v*s)^2 := by
      rw [gram2]
      ring

theorem det_square_of_products {K : Type*} [Field K]
    (D a b c det cross i j k : K)
    (hTwo : (2 : K) ≠ 0) (hD : D ≠ 0)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (ha : a=D*i^2) (hb : b=D*j^2) (hc : c=D*k^2)
    (hp : a*b*c=4*D*det*cross^2) :
    ∃ t : K, det=t^2 := by
  have hn : a*b*c ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
  have hcross : cross ≠ 0 := by
    intro hz
    apply hn
    rw [hp,hz]
    ring
  have hh : D*(det*(2*cross)^2-(D*i*j*k)^2)=0 := by
    rw [ha,hb,hc] at hp
    linear_combination -hp
  have he : det*(2*cross)^2=(D*i*j*k)^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD)
  refine ⟨D*i*j*k/(2*cross),?_⟩
  rw [div_pow]
  exact (eq_div_iff (pow_ne_zero 2 (mul_ne_zero hTwo hcross))).2 he

/-- Three equal-norm spokes are impossible if their three chords share
the spoke's squareclass and the binary form has nonsquare determinant. -/
theorem no_same_class_star {K : Type*} [Field K]
    (A B C x y u v s t i j k : K)
    (hTwo : (2 : K) ≠ 0)
    (hdet : ∀ z : K, A*C-B^2 ≠ z^2)
    (hD : Q A B C x y ≠ 0)
    (ha0 : Q A B C u v ≠ 0) (hb0 : Q A B C s t ≠ 0)
    (hc0 : Q A B C (u-s) (v-t) ≠ 0)
    (hu : Q A B C (x+u) (y+v)=Q A B C x y)
    (hs : Q A B C (x+s) (y+t)=Q A B C x y)
    (ha : Q A B C u v=Q A B C x y*i^2)
    (hb : Q A B C s t=Q A B C x y*j^2)
    (hc : Q A B C (u-s) (v-t)=Q A B C x y*k^2) : False := by
  obtain ⟨z,hz⟩ := det_square_of_products
    (Q A B C x y) (Q A B C u v) (Q A B C s t)
    (Q A B C (u-s) (v-t)) (A*C-B^2) (u*t-v*s) i j k
    hTwo hD ha0 hb0 hc0 ha hb hc (circle_product A B C x y u v s t hu hs)
  exact hdet z hz

end W50.SquareclassStar

#print axioms W50.SquareclassStar.gram2
#print axioms W50.SquareclassStar.gram3_scaled
#print axioms W50.SquareclassStar.q_add
#print axioms W50.SquareclassStar.q_sub
#print axioms W50.SquareclassStar.circle_product
#print axioms W50.SquareclassStar.det_square_of_products
#print axioms W50.SquareclassStar.no_same_class_star
