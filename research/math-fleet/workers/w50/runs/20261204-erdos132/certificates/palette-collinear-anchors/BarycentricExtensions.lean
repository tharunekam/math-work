import ExtensionAnchors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Erdos132.BarycentricExtensions
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.ExtensionAnchors (det heron heron_eq)

structure Triangle (ι : Type*) where
  a : ι
  b : ι
  c : ι

def denominator [CommRing F] (a b c : F) : F := 4*a*b-(a+b-c)^2
def firstWeight [CommRing F] (a b c u v : F) : F := 2*b*(a+u)-(a+b-c)*(b+v)
def secondWeight [CommRing F] (a b c u v : F) : F := 2*a*(b+v)-(a+b-c)*(a+u)

def weights [Field F] (d : ι → ι → F) (t : Triangle ι) (u v : F) : F × F :=
  let a := d t.a t.b
  let b := d t.a t.c
  let c := d t.b t.c
  (firstWeight a b c u v/denominator a b c,secondWeight a b c u v/denominator a b c)

def mean [CommRing F] (w : F × F) (a b c : F) : F := a+w.1*(b-a)+w.2*(c-a)

def spread [CommRing F] (d : ι → ι → F) (t : Triangle ι) (w : F × F) : F :=
  (1-w.1-w.2)*w.1*d t.a t.b+(1-w.1-w.2)*w.2*d t.a t.c+w.1*w.2*d t.b t.c

def toCore [CommRing F] (d : ι → ι → F) (t : Triangle ι) (w : F × F) (i : ι) : F :=
  mean w (d t.a i) (d t.b i) (d t.c i)-spread d t w

def between [CommRing F] (d : ι → ι → F) (s t : Triangle ι) (u v : F × F) : F :=
  mean v (toCore d s u t.a) (toCore d s u t.b) (toCore d s u t.c)-spread d t v

noncomputable def distanceMatrix (positions : ι → Plane) : ι → ι → ℝ :=
  fun i j=>sqDist (positions i) (positions j)

def Represents (positions : ι → Plane) (p : Plane) (t : Triangle ι) (w : ℝ × ℝ) : Prop :=
  ∀ i : Fin 2, p i=mean w ((positions t.a) i) ((positions t.b) i) ((positions t.c) i)

theorem area (a b c : Plane) :
    denominator (sqDist a b) (sqDist a c) (sqDist b c) = 4*(det a b c)^2 := by
  calc
    _ = heron (sqDist a b) (sqDist a c) (sqDist b c) := by unfold denominator heron; ring
    _ = _ := heron_eq a b c

/-- The coordinates of an actual outsider are forced by the two differences
of its three normalized spoke measurements. A circumcenter uses u=v=0. -/
theorem forced (positions : ι → Plane) (p : Plane) (t : Triangle ι) (u v : ℝ)
    (independent : det (positions t.a) (positions t.b) (positions t.c) ≠ 0)
    (db : u = sqDist p (positions t.a)-sqDist p (positions t.b))
    (dc : v = sqDist p (positions t.a)-sqDist p (positions t.c)) :
    Represents positions p t (weights (distanceMatrix positions) t u v) := by
  let a := positions t.a
  let b := positions t.b
  let c := positions t.c
  let A := sqDist a b
  let B := sqDist a c
  let C := sqDist b c
  let H := denominator A B C
  let X := firstWeight A B C u v
  let Y := secondWeight A B C u v
  have nonzero : H≠0 := by
    change denominator (sqDist a b) (sqDist a c) (sqDist b c)≠0
    rw [area]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ independent)
  intro i
  change p i = a i + X/H*(b i-a i)+Y/H*(c i-a i)
  have cleared : p i*H=a i*H+X*(b i-a i)+Y*(c i-a i) := by
    change u = sqDist p a-sqDist p b at db
    change v = sqDist p a-sqDist p c at dc
    fin_cases i <;> simp only [H,X,Y,A,B,C,db,dc,denominator,firstWeight,secondWeight,sqDist_coords] <;> ring
  field_simp [nonzero]
  <;> linear_combination cleared

private theorem symm_distance (p q : Plane) : sqDist p q=sqDist q p :=
  congrArg (fun x : ℝ=>x^2) (dist_comm p q)

theorem to_any (positions : ι → Plane) (p q : Plane) (t : Triangle ι) (w : ℝ × ℝ)
    (physical : Represents positions p t w) :
    sqDist p q=mean w (sqDist (positions t.a) q) (sqDist (positions t.b) q)
      (sqDist (positions t.c) q)-spread (distanceMatrix positions) t w := by
  simp only [spread,distanceMatrix,sqDist_coords,physical 0,physical 1,mean]
  ring

theorem to_core (positions : ι → Plane) (p : Plane) (t : Triangle ι) (w : ℝ × ℝ)
    (physical : Represents positions p t w) (i : ι) :
    sqDist p (positions i)=toCore (distanceMatrix positions) t w i :=
  to_any positions p (positions i) t w physical

theorem two_new (positions : ι → Plane) (p q : Plane) (s t : Triangle ι) (u v : ℝ × ℝ)
    (physicalP : Represents positions p s u) (physicalQ : Represents positions q t v) :
    sqDist p q=between (distanceMatrix positions) s t u v := by
  rw [symm_distance p q,to_any positions q p t v physicalQ]
  rw [symm_distance (positions t.a) p,symm_distance (positions t.b) p,
    symm_distance (positions t.c) p]
  rw [to_core positions p s u physicalP,to_core positions p s u physicalP,
    to_core positions p s u physicalP]
  rfl

end Erdos132.BarycentricExtensions
#print axioms Erdos132.BarycentricExtensions.forced
#print axioms Erdos132.BarycentricExtensions.to_core
#print axioms Erdos132.BarycentricExtensions.two_new
