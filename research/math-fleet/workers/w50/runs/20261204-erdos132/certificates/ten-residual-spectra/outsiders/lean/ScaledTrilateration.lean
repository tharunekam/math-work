import PlanarGram

/-! Polynomial formulas for trilateration. Every measurement is multiplied by the same
squared area. These expressions can be specialized without inverting that area. -/

namespace Erdos132.ScaledTrilateration

open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

def areaFactor [CommRing K] (a b c : K) : K := 4*a*b-(a+b-c)^2

def normNumerator [CommRing K] (a b c u v : K) : K :=
  b*(a+u)^2-(a+b-c)*(a+u)*(b+v)+a*(b+v)^2

def spokeNumerator [CommRing K] (a b c u v ra rb rc : K) : K :=
  normNumerator a b c u v + areaFactor a b c*ra -
    (2*b*(a+u)-(a+b-c)*(b+v))*(a+ra-rb) -
    (2*a*(b+v)-(a+b-c)*(a+u))*(b+ra-rc)

theorem three_measured (a b c p : Plane) :
    areaFactor (sqDist a b) (sqDist a c) (sqDist b c) * sqDist p a =
    normNumerator (sqDist a b) (sqDist a c) (sqDist b c)
      (sqDist p a - sqDist p b) (sqDist p a - sqDist p c) := by
  simp only [areaFactor,normNumerator,sqDist_coords]
  ring

theorem scaled_spoke (a b c p q : Plane) :
    areaFactor (sqDist a b) (sqDist a c) (sqDist b c) * sqDist p q =
    spokeNumerator (sqDist a b) (sqDist a c) (sqDist b c)
      (sqDist p a - sqDist p b) (sqDist p a - sqDist p c)
      (sqDist a q) (sqDist b q) (sqDist c q) := by
  simp only [areaFactor,normNumerator,spokeNumerator,sqDist_coords]
  ring

theorem map_area {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a b c : A) :
    f (areaFactor a b c) = areaFactor (f a) (f b) (f c) := by
  simp [areaFactor]

theorem map_norm {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a b c u v : A) :
    f (normNumerator a b c u v) = normNumerator (f a) (f b) (f c) (f u) (f v) := by
  simp [normNumerator]

theorem map_spoke {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a b c u v ra rb rc : A) :
    f (spokeNumerator a b c u v ra rb rc) =
      spokeNumerator (f a) (f b) (f c) (f u) (f v) (f ra) (f rb) (f rc) := by
  simp [spokeNumerator,normNumerator,areaFactor]

#print axioms three_measured
#print axioms scaled_spoke
#print axioms map_spoke

end Erdos132.ScaledTrilateration
