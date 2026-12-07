import OrbitBoxAlgebra

namespace E138Regularity.Higher

open Lean.Grind
variable {R : Type} [CommSemiring R]

def orbitProduct {I : Type} (xs : List I) (f : I → R) : R :=
  xs.foldr (fun x z => f x*z) 1

private theorem product_append {I : Type} (xs ys : List I) (f : I → R) :
    orbitProduct (xs++ys) f = orbitProduct xs f * orbitProduct ys f := by
  induction xs with
  | nil => exact (Semiring.one_mul _).symm
  | cons x xs ih =>
    change f x * orbitProduct (xs++ys) f=(f x*orbitProduct xs f)*orbitProduct ys f
    rw [ih,Semiring.mul_assoc]

private theorem product_distrib {I : Type} (xs : List I) (f g : I → R) :
    orbitProduct xs (fun x => f x*g x)=orbitProduct xs f*orbitProduct xs g := by
  induction xs with
  | nil => exact (Semiring.mul_one (1:R)).symm
  | cons x xs ih =>
    change (f x*g x)*orbitProduct xs (fun y => f y*g y)=(f x*orbitProduct xs f)*(g x*orbitProduct xs g)
    rw [ih]
    grind

def orbitGridWeight {X Y : Type} (A : X → Y → R) (u : List X) (v : List Y) : R :=
  orbitProduct u (fun x => orbitProduct v (A x))

theorem orbitGridWeight_rows {X Y : Type} (A : X → Y → R) (u u' : List X) (v : List Y) :
    orbitGridWeight A (u++u') v = orbitGridWeight A u v*orbitGridWeight A u' v :=
  product_append _ _ _

theorem orbitGridWeight_cols {X Y : Type} (A : X → Y → R) (u : List X) (v v' : List Y) :
    orbitGridWeight A u (v++v')=orbitGridWeight A u v*orbitGridWeight A u v' := by
  unfold orbitGridWeight
  simp only [product_append]
  exact product_distrib _ _ _

/-- The collection of tuples obtained by taking all ordered pairs of
the old tuples and concatenating each pair. -/
def doubleOrbitTuples {I : Type} (us : List (List I)) :=
  us.flatMap (fun u => us.map (fun u' => u++u'))

theorem orbitSum_double_tuples {I : Type} (us : List (List I)) (f : List I → R)
    (mult : ∀ u v, f (u++v)=f u*f v) :
    orbitSum (doubleOrbitTuples us) f = (orbitSum us f)^2 := by
  unfold doubleOrbitTuples orbitSum
  rw [List.map_flatMap,orbitTotal_flatMap]
  simp only [List.map_map,Function.comp_def,mult,orbitTotal_map_mul_left]
  let S := orbitTotal (us.map f)
  change orbitTotal (us.map (fun u => f u*S))=S^2
  have scale := orbitTotal_map_mul_left us f S
  have commute : (fun u => f u*S)=(fun u => S*f u) := by
    funext u
    exact CommSemiring.mul_comm _ _
  rw [commute,scale,Semiring.pow_two]

end E138Regularity.Higher
