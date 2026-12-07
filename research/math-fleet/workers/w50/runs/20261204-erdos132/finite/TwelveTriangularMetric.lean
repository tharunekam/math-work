import PlanarGram
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Erdos132.TwelveTriangular.Metric
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
noncomputable section

def vector (o p : Plane) : ℝ × ℝ := (p 0-o 0,p 1-o 1)
def scalar (u v : ℝ × ℝ) : ℝ := u.1*v.1+u.2*v.2

/-- Twice the scalar product of the two displacement vectors. -/
def weight (o b p : Plane) : ℝ := sqDist o b+sqDist o p-sqDist b p

theorem flip (a b : Plane) : sqDist a b=sqDist b a :=
  congrArg (fun r : ℝ => r^2) (dist_comm a b)

theorem self (a : Plane) : sqDist a a=0 := by simp [sqDist]

private theorem length (o p : Plane) : scalar (vector o p) (vector o p)=sqDist o p := by
  simp only [scalar,vector,sqDist_coords]
  ring

private theorem polar (o b c : Plane) : 2*scalar (vector o b) (vector o c)=weight o b c := by
  simp only [scalar,vector,weight,sqDist_coords]
  ring

private theorem difference (o b p r : Plane) :
    weight o b p-weight o b r=2*scalar (vector o b) (vector r p) := by
  simp only [scalar,vector,weight,sqDist_coords]
  ring

theorem origin_weight (o b : Plane) : weight o b o=0 := by
  rw [weight,self,flip b o]
  ring

private theorem metric_in_frame (u v t : ℝ × ℝ) {L : ℝ} (pos : 0<L)
    (left : scalar u u=L) (right : scalar v v=L) (mixed : 2*scalar u v=L) :
    3*L*scalar t t=(2*scalar u t)^2-(2*scalar u t)*(2*scalar v t)+(2*scalar v t)^2 := by
  have identity :
      4*(scalar u u*scalar v v-(scalar u v)^2)*scalar t t =
      scalar v v*(2*scalar u t)^2-2*(scalar u v)*(2*scalar u t)*(2*scalar v t)+
        scalar u u*(2*scalar v t)^2 := by
    simp only [scalar]
    ring
  rw [left,right,show scalar u v=L/2 by linarith] at identity
  have zero : L*(3*L*scalar t t-
      ((2*scalar u t)^2-(2*scalar u t)*(2*scalar v t)+(2*scalar v t)^2))=0 := by
    linear_combination identity
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')

/-- Distances to the vertices of an equilateral frame recover the distance
between any two points of the ambient Euclidean plane. The side square L
can be arbitrary and positive. -/
theorem chart_distance (o b c p r : Plane) {L : ℝ} (pos : 0<L)
    (ob : sqDist o b=L) (oc : sqDist o c=L) (bc : sqDist b c=L) :
    3*L*sqDist p r=
      (weight o b p-weight o b r)^2-
      (weight o b p-weight o b r)*(weight o c p-weight o c r)+
      (weight o c p-weight o c r)^2 := by
  have cross : 2*scalar (vector o b) (vector o c)=L := by
    rw [polar,weight,ob,oc,bc]
    ring
  have h := metric_in_frame (vector o b) (vector o c) (vector r p) pos
    ((length o b).trans ob) ((length o c).trans oc) cross
  rw [length,flip r p] at h
  rw [difference,difference]
  exact h

end
end Erdos132.TwelveTriangular.Metric
#print axioms Erdos132.TwelveTriangular.Metric.origin_weight
#print axioms Erdos132.TwelveTriangular.Metric.chart_distance
