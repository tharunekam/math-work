import OrbitBoxAlgebra

namespace E138Regularity.Higher

open Lean.Grind Std

variable {R : Type} [CommRing R]

def orbitNormSq (u : R × R) := u.1^2+u.2^2
def orbitProductRe (u z : R × R) := u.1*z.1-u.2*z.2
def orbitProductIm (u z : R × R) := u.1*z.2+u.2*z.1

private theorem same_coordinate (u z : R × R) :
    (orbitProductRe u z)^2+(orbitProductIm u z)^2 = orbitNormSq u * orbitNormSq z := by
  dsimp [orbitNormSq,orbitProductRe,orbitProductIm]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The two missing squares in the mixed term are the real and imaginary
parts of the determinant of (conj u, z) and (conj v, w). -/
private theorem cross_coordinates (u z v w : R × R) :
    2*(orbitProductRe u z*orbitProductRe v w + orbitProductIm u z*orbitProductIm v w) ≤
      orbitNormSq u*orbitNormSq w + orbitNormSq v*orbitNormSq z := by
  let dr := u.1*w.1+u.2*w.2-v.1*z.1-v.2*z.2
  let di := u.1*w.2-u.2*w.1-v.1*z.2+v.2*z.1
  have ident : 2*(orbitProductRe u z*orbitProductRe v w + orbitProductIm u z*orbitProductIm v w)
      + dr^2 + di^2 = orbitNormSq u*orbitNormSq w + orbitNormSq v*orbitNormSq z := by
    dsimp [orbitNormSq,orbitProductRe,orbitProductIm,dr,di]
    grind
  have hr : 0 ≤ dr^2 := OrderedRing.sq_nonneg
  have hi : 0 ≤ di^2 := OrderedRing.sq_nonneg
  grind

private theorem cross_sum {I : Type} (xs : List I) (u z : R × R) (v w : I → R × R) :
    2*(orbitProductRe u z * orbitSum xs (fun j => orbitProductRe (v j) (w j)) +
       orbitProductIm u z * orbitSum xs (fun j => orbitProductIm (v j) (w j))) ≤
    orbitNormSq u * orbitSum xs (fun j => orbitNormSq (w j)) +
      orbitSum xs (fun j => orbitNormSq (v j)) * orbitNormSq z := by
  induction xs with
  | nil => change 2*(_*0+_*0) ≤ _*0+0*_; grind
  | cons j js ih =>
    let ph := orbitProductRe (v j) (w j)
    let qh := orbitProductIm (v j) (w j)
    let pt := orbitSum js (fun i => orbitProductRe (v i) (w i))
    let qt := orbitSum js (fun i => orbitProductIm (v i) (w i))
    let ah := orbitNormSq (v j)
    let bh := orbitNormSq (w j)
    let atail := orbitSum js (fun i => orbitNormSq (v i))
    let btail := orbitSum js (fun i => orbitNormSq (w i))
    let a := orbitNormSq u
    let b := orbitNormSq z
    let p := orbitProductRe u z
    let q := orbitProductIm u z
    change 2*(p*(ph+pt)+q*(qh+qt)) ≤ a*(bh+btail)+(ah+atail)*b
    calc
      _ = 2*(p*ph+q*qh)+2*(p*pt+q*qt) := by grind
      _ ≤ (a*bh+ah*b)+(a*btail+atail*b) :=
        OrderedAdd.add_le_add (cross_coordinates u z (v j) (w j)) ih
      _ = _ := by grind

/-- Complex Cauchy-Schwarz in Cartesian coordinates, with ordinary
unnormalized sums. It applies over any linearly ordered commutative ring
and includes repeated indices, zero weights, and empty lists. -/
theorem finite_complex_cauchy_schwarz {I : Type} (xs : List I) (v w : I → R × R) :
    (orbitSum xs (fun j => orbitProductRe (v j) (w j)))^2 +
      (orbitSum xs (fun j => orbitProductIm (v j) (w j)))^2 ≤
      orbitSum xs (fun j => orbitNormSq (v j)) * orbitSum xs (fun j => orbitNormSq (w j)) := by
  induction xs with
  | nil => change (0:R)^2+0^2 ≤ 0*0; grind
  | cons j js ih =>
    let ph := orbitProductRe (v j) (w j)
    let qh := orbitProductIm (v j) (w j)
    let pt := orbitSum js (fun i => orbitProductRe (v i) (w i))
    let qt := orbitSum js (fun i => orbitProductIm (v i) (w i))
    let ah := orbitNormSq (v j)
    let bh := orbitNormSq (w j)
    let atail := orbitSum js (fun i => orbitNormSq (v i))
    let btail := orbitSum js (fun i => orbitNormSq (w i))
    have same : ph^2+qh^2=ah*bh := same_coordinate (v j) (w j)
    change (ph+pt)^2+(qh+qt)^2 ≤ (ah+atail)*(bh+btail)
    calc
      _ = ((ph^2+qh^2)+(pt^2+qt^2))+2*(ph*pt+qh*qt) := by grind
      _ ≤ (ah*bh+atail*btail)+(ah*btail+atail*bh) := by
        rw [same]
        exact OrderedAdd.add_le_add (OrderedAdd.add_le_add (Std.le_refl _) ih)
          (cross_sum js (v j) (w j) v w)
      _ = _ := by grind

end E138Regularity.Higher
