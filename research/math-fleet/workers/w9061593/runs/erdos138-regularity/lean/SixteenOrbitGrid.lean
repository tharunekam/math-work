import OrbitGridMoments
import RealOrbitBox

namespace E138Regularity.Higher

open Lean.Grind Std

def orbitRowPairs {X : Type} (xs : List X) := doubleOrbitTuples (xs.map (fun x => [x]))
def orbitRowQuads {X : Type} (xs : List X) := doubleOrbitTuples (orbitRowPairs xs)

private theorem two_sum {X R : Type} [CommSemiring R] (xs : List X) (f : List X → R) :
    orbitSum (orbitRowPairs xs) f = orbitSum xs (fun x => orbitSum xs (fun x' => f [x,x'])) := by
  unfold orbitRowPairs doubleOrbitTuples orbitSum
  rw [List.map_flatMap,orbitTotal_flatMap]
  simp only [List.map_map,Function.comp_def,List.cons_append,List.nil_append]

private theorem two_card {X R : Type} [CommSemiring R] (xs : List X) :
    orbitCard (R:=R) (orbitRowPairs xs) = (orbitCard (R:=R) xs)^2 := by
  rw [orbitCard,two_sum]
  let c := orbitCard (R:=R) xs
  change orbitSum xs (fun _ => c)=c^2
  have h := orbitTotal_map_mul_left xs (fun _ => (1:R)) c
  change orbitSum xs (fun _ => c*1)=c*c at h
  simpa only [Semiring.mul_one,Semiring.pow_two] using h

private theorem two_weight {X Y R : Type} [CommSemiring R] (A : X → Y → R) (x x' : X) (y z : Y) :
    orbitGridWeight A [x,x'] [y,z]=A x y*A x z*A x' y*A x' z := by
  dsimp [orbitGridWeight,orbitProduct]
  grind

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem square_up {a b : R} (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  have hb := Std.le_trans ha h
  rw [Semiring.pow_two,Semiring.pow_two]
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left h ha)
    (OrderedRing.mul_le_mul_of_nonneg_right h hb)

private theorem lift_fourth_to_sixteenth {T m n E H : R} (first : T^4 ≤ (m*n)^2*E)
    (second : E^4 ≤ m^4*n^4*H) : T^16 ≤ (m*n)^12*H := by
  have T4 : 0 ≤ T^4 := by
    have e : T^4=(T^2)^2 := by grind
    rw [e]
    exact OrderedRing.sq_nonneg
  have once := square_up T4 first
  have twice := square_up (show 0 ≤ (T^4)^2 from OrderedRing.sq_nonneg) once
  have pos8 : 0 ≤ (m*n)^8 := by
    have e : (m*n)^8=((m*n)^4)^2 := by grind
    rw [e]
    exact OrderedRing.sq_nonneg
  have factor := OrderedRing.mul_le_mul_of_nonneg_left second pos8
  change T^16 ≤ (m*n)^12*H
  calc
    _ = ((T^4)^2)^2 := by grind
    _ ≤ (((m*n)^2*E)^2)^2 := twice
    _ = (m*n)^8*E^4 := by grind
    _ ≤ (m*n)^8*(m^4*n^4*H) := factor
    _ = _ := by grind


/-- A rank-one correlation alpha of real bounded weights forces a
sixteen-edge 4-by-4 grid moment at least alpha^16, with uniform averaging.
In this unnormalized statement the exact cardinality factor is (|X||Y|)^12. -/
theorem sixteen_orbit_grid_bound {X Y : Type} (xs : List X) (ys : List Y)
    (u : X → R) (v : Y → R) (A : X → Y → R) (hu : ∀ x, (u x)^2 ≤ 1) (hv : ∀ y, (v y)^2 ≤ 1) :
    let T := orbitSum xs (fun x => u x*orbitSum ys (fun y => v y*A x y))
    T^16 ≤ (orbitCard (R:=R) xs*orbitCard (R:=R) ys)^12 *
      orbitGridMoment A (orbitRowQuads xs) (orbitRowQuads ys) := by
  intro T
  let E := orbitGridMoment A (orbitRowPairs xs) (orbitRowPairs ys)
  let H := orbitGridMoment A (orbitRowQuads xs) (orbitRowQuads ys)
  let m := orbitCard (R:=R) xs
  let n := orbitCard (R:=R) ys
  have Eeq : E=orbitSum ys (fun y => orbitSum ys (fun z => orbitSum xs (fun x => orbitSum xs
      (fun x' => A x y*A x z*A x' y*A x' z)))) := by
    dsimp only [E,orbitGridMoment]
    rw [orbitSum_exchange]
    simp only [two_sum,two_weight]
  have raw := finite_bounded_orbit_box (realOrbitCoordinates R) xs ys u v A
    (by simpa only [realOrbit_normSq] using hu) (by simpa only [realOrbit_normSq] using hv)
  have first : T^4 ≤ (m*n)^2*E := by
    rw [Eeq]
    have p : T^4=(T^2)^2 := by grind
    rw [p]
    have re (z : R) : ((realOrbitCoordinates R).pair z).1=z := rfl
    have star (z : R) : (realOrbitCoordinates R).star z=z := rfl
    simp only [realOrbit_normSq,re,star] at raw
    exact raw
  have dbl := double_orbit_grid_moment A (orbitRowPairs xs) (orbitRowPairs ys)
  have second : E^4 ≤ m^4*n^4*H := by
    rw [two_card,two_card] at dbl
    have mm : (m^2)^2=m^4 := by grind
    have nn : (n^2)^2=n^4 := by grind
    change E^4 ≤ (m^2)^2*(n^2)^2*H at dbl
    rwa [mm,nn] at dbl
  exact lift_fourth_to_sixteenth first second

end E138Regularity.Higher
