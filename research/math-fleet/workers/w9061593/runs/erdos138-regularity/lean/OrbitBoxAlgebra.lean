import OrbitTransportAlgebra

namespace E138Regularity.Higher

open Lean.Grind

def orbitSum {X R : Type} [CommSemiring R] (xs : List X) (f : X → R) : R :=
  orbitTotal (xs.map f)

private theorem sum_congr {X R : Type} [CommSemiring R] (xs : List X) {f g : X → R}
    (h : ∀ x, f x=g x) : orbitSum xs f=orbitSum xs g := by rw [funext h]

private theorem sum_scalar {X R : Type} [CommSemiring R] (xs : List X) (c : R) (f : X → R) :
    orbitSum xs (fun x => c*f x)=c*orbitSum xs f := orbitTotal_map_mul_left xs f c

private theorem sum_swap {X Y R : Type} [CommSemiring R] (xs : List X) (ys : List Y)
    (F : X → Y → R) :
    orbitSum xs (fun x => orbitSum ys (F x))=orbitSum ys (fun y => orbitSum xs (fun x => F x y)) := by
  have p := orbit_grid_transpose xs ys F
  have e := p.foldr_eq' (f:=(·+·)) (fun a _ b _ z => by
    rw [← Semiring.add_assoc,Semiring.add_comm b a,Semiring.add_assoc]) (0:R)
  change orbitTotal _=orbitTotal _ at e
  simpa only [orbitTotal_flatMap,orbitSum] using e

private theorem product_sums {X Y R : Type} [CommSemiring R] (xs : List X) (ys : List Y)
    (f : X → R) (g : Y → R) :
    orbitSum xs f * orbitSum ys g=orbitSum xs (fun x => orbitSum ys (fun y => f x*g y)) := by
  calc
    _ = orbitSum ys g * orbitSum xs f := CommSemiring.mul_comm _ _
    _ = orbitSum xs (fun x => orbitSum ys g * f x) := (sum_scalar _ _ _).symm
    _ = _ := by
      apply sum_congr
      intro x
      rw [sum_scalar,CommSemiring.mul_comm]

private theorem star_sum {X R : Type} [CommSemiring R] (star : R → R)
    (s0 : star 0=0) (sadd : ∀ a b, star (a+b)=star a+star b)
    (xs : List X) (f : X → R) :
    star (orbitSum xs f) = orbitSum xs (fun x => star (f x)) := by
  induction xs with
  | nil => exact s0
  | cons x xs ih =>
    change star (f x + orbitSum xs f) = star (f x) + orbitSum xs (fun y => star (f y))
    rw [sadd,ih]

/-- The exact Gram identity behind the first Cauchy-Schwarz step.
It holds for any additive and multiplicative conjugation on any
commutative semiring, and for lists with arbitrary multiplicities. -/
theorem weighted_orbit_gram_identity {X Y R : Type} [CommSemiring R]
    (star : R → R) (s0 : star 0=0) (sadd : ∀ a b, star (a+b)=star a+star b)
    (smul : ∀ a b, star (a*b)=star a*star b)
    (xs : List X) (ys : List Y) (v : Y → R) (A : X → Y → R) :
    orbitSum xs (fun x => star (orbitSum ys (fun y => v y*A x y)) *
      orbitSum ys (fun y => v y*A x y)) =
    orbitSum ys (fun y => orbitSum ys (fun z =>
      (star (v y)*v z) * orbitSum xs (fun x => star (A x y)*A x z))) := by
  let T (x : X) (y z : Y) := (star (v y)*v z)*(star (A x y)*A x z)
  have row (x : X) : star (orbitSum ys (fun y => v y*A x y)) * orbitSum ys (fun y => v y*A x y) =
      orbitSum ys (fun y => orbitSum ys (fun z => T x y z)) := by
    rw [star_sum star s0 sadd,product_sums]
    apply sum_congr
    intro y
    apply sum_congr
    intro z
    dsimp [T]
    rw [smul]
    grind
  calc
    _ = orbitSum xs (fun x => orbitSum ys (fun y => orbitSum ys (fun z => T x y z))) :=
      sum_congr xs row
    _ = _ := by
      rw [sum_swap xs ys]
      apply sum_congr
      intro y
      rw [sum_swap xs ys]
      apply sum_congr
      intro z
      exact sum_scalar _ _ _

/-- Expanding the squared Gram coefficient gives the four orbit edges
with the required alternating conjugates. -/
theorem orbit_rectangle_expansion {X Y R : Type} [CommSemiring R]
    (star : R → R) (s0 : star 0=0) (sadd : ∀ a b, star (a+b)=star a+star b)
    (smul : ∀ a b, star (a*b)=star a*star b) (invol : ∀ a, star (star a)=a)
    (xs : List X) (ys : List Y) (A : X → Y → R) :
    orbitSum ys (fun y => orbitSum ys (fun z =>
      star (orbitSum xs (fun x => star (A x y)*A x z)) *
        orbitSum xs (fun x => star (A x y)*A x z))) =
    orbitSum ys (fun y => orbitSum ys (fun z => orbitSum xs (fun x => orbitSum xs (fun x' =>
      A x y * star (A x z) * star (A x' y) * A x' z)))) := by
  apply sum_congr
  intro y
  apply sum_congr
  intro z
  rw [star_sum star s0 sadd,product_sums]
  apply sum_congr
  intro x
  apply sum_congr
  intro x'
  rw [smul,invol]
  grind

end E138Regularity.Higher
