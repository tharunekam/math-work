import OrbitBoxBound

namespace E138Regularity.Higher

open Lean.Grind Std

def realOrbitCoordinates (R : Type) [CommRing R] : OrbitCoordinateModel R R where
  pair := fun z => (z,0)
  star := id
  zero_pair := rfl
  add_pair := by intro z w; change (z+w,0)=(z+w,0+0); rw [Semiring.add_zero]
  mul_pair := by
    intro z w
    dsimp [orbitProductRe,orbitProductIm]
    apply Prod.ext <;> grind
  star_pair := by intro z; change (z,0)=(z,-0); apply Prod.ext <;> grind
  star_zero := rfl
  star_add := by intros; rfl
  star_mul := by intros; rfl
  star_invol := by intros; rfl

theorem realOrbit_normSq {R : Type} [CommRing R] (z : R) :
    (realOrbitCoordinates R).normSq z = z^2 := by
  dsimp [OrbitCoordinateModel.normSq,realOrbitCoordinates,orbitNormSq]
  grind

/-- Real-valued orbit tests suffice whenever the underlying derivative
is real: projecting a complex test to its real part preserves its real
correlation. This is the resulting exact four-corner bound. -/
theorem finite_real_orbit_box {X Y R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (xs : List X) (ys : List Y) (u : X → R) (v : Y → R) (A : X → Y → R) :
    let T := orbitSum xs (fun x => u x*orbitSum ys (fun y => v y*A x y))
    T^4 ≤ (orbitSum xs (fun x => (u x)^2))^2 *
      orbitSum (orbitPairs ys) (fun p => (v p.1*v p.2)^2) *
      orbitSum ys (fun y => orbitSum ys (fun z => orbitSum xs (fun x => orbitSum xs (fun x' =>
        A x y*A x z*A x' y*A x' z)))) := by
  intro T
  have bound := finite_weighted_orbit_box_bound (realOrbitCoordinates R) xs ys u v A
  dsimp only at bound
  simp only [realOrbit_normSq] at bound
  have e : T^4=(T^2)^2 := by grind
  rw [e]
  exact bound

end E138Regularity.Higher
