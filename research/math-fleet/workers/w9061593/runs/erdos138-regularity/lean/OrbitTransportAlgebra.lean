import OrbitTransportPerm

namespace E138Regularity.Higher

open Lean.Grind

/-- Commutative addition over an explicitly enumerated finite list. -/
def orbitTotal {R : Type} [CommSemiring R] (xs : List R) : R := xs.foldr (·+·) 0

theorem orbitTotal_append {R : Type} [CommSemiring R] (xs ys : List R) :
    orbitTotal (xs++ys) = orbitTotal xs + orbitTotal ys := by
  induction xs with
  | nil =>
    change orbitTotal ys = 0 + orbitTotal ys
    rw [Semiring.add_comm 0,Semiring.add_zero]
  | cons x xs ih =>
    change x + orbitTotal (xs++ys) = (x+orbitTotal xs)+orbitTotal ys
    rw [ih,Semiring.add_assoc]

theorem orbitTotal_flatMap {X R : Type} [CommSemiring R]
    (xs : List X) (f : X → List R) :
    orbitTotal (xs.flatMap f) = orbitTotal (xs.map (fun x => orbitTotal (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,orbitTotal_append,ih]
    rfl

theorem orbitTotal_map_mul_left {J R : Type} [CommSemiring R]
    (js : List J) (f : J → R) (w : R) :
    orbitTotal (js.map (fun j => w*f j)) = w*orbitTotal (js.map f) := by
  induction js with
  | nil => exact (Semiring.mul_zero w).symm
  | cons j js ih =>
    change w*f j + orbitTotal (js.map (fun v => w*f v)) = w*(f j+orbitTotal (js.map f))
    rw [ih,Semiring.left_distrib]

/-- Exact cyclic shear for weighted orbit correlations in any commutative
semiring. The start-dependent weight stays paired with its original phase.
With w equal to the unit dual, the right side sums absolute row correlations. -/
theorem weighted_orbit_transport {X J R : Type} [CommSemiring R]
    (xs : List X) (js : List J) (shift back : J → X → X)
    (translation : ∀ j, (xs.map (shift j)).Perm xs)
    (inverse : ∀ j a, back j (shift j a)=a)
    (F w : X → R) (phase : X → J → R) :
    orbitTotal (xs.map (fun x => F x * orbitTotal
      (js.map (fun j => w (back j x) * phase (back j x) j)))) =
    orbitTotal (xs.map (fun a => w a * orbitTotal
      (js.map (fun j => F (shift j a) * phase a j)))) := by
  let col (j : J) (a x : X) := F x * (w a * phase a j)
  have perm := orbit_start_endpoint_transport xs js shift back translation inverse col
  have transported := perm.foldr_eq' (f := (·+·))
    (fun u _ v _ z => by rw [← Semiring.add_assoc,Semiring.add_comm v u,Semiring.add_assoc]) (0 : R)
  change orbitTotal _ = orbitTotal _ at transported
  rw [orbitTotal_flatMap,orbitTotal_flatMap] at transported
  have src (a : X) : orbitTotal (js.map (fun j => col j a (shift j a))) =
      w a * orbitTotal (js.map (fun j => F (shift j a)*phase a j)) := by
    rw [← orbitTotal_map_mul_left]
    apply congrArg orbitTotal
    apply congrArg (fun f : J → R => js.map f)
    funext j
    dsimp [col]
    rw [← Semiring.mul_assoc,CommSemiring.mul_comm (F (shift j a)) (w a),Semiring.mul_assoc]
  have dst (x : X) : orbitTotal (js.map (fun j => col j (back j x) x)) =
      F x * orbitTotal (js.map (fun j => w (back j x)*phase (back j x) j)) :=
    orbitTotal_map_mul_left js _ _
  simpa only [src,dst] using transported.symm

end E138Regularity.Higher
