import PatternRestriction
import Mathlib.Geometry.Euclidean.Sphere.Basic

namespace Erdos132.SparseCircleRestriction

open EuclideanGeometry
open Erdos132.PlanarGram Erdos132.PatternSoundness Erdos132.PatternRestriction

/-- Two centres cannot see the same ordered pair of radii at three distinct sites. -/
theorem no_three (a b p q r : Plane) (ab : a ≠ b) (pq : p ≠ q)
    (rp : r ≠ p) (rq : r ≠ q)
    (aq : dist q a = dist p a) (ar : dist r a = dist p a)
    (bq : dist q b = dist p b) (br : dist r b = dist p b) : False := by
  let A : Sphere Plane := ⟨a, dist p a⟩
  let B : Sphere Plane := ⟨b, dist p b⟩
  have hc : A ≠ B := fun h => ab (congrArg Sphere.center h)
  have ha : p ∈ A := by change dist p a = dist p a; rfl
  have hq : q ∈ A := aq
  have hr : r ∈ A := ar
  have hb : p ∈ B := by change dist p b = dist p b; rfl
  have hq' : q ∈ B := bq
  have hr' : r ∈ B := br
  have dim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two dim hc pq ha hq hr hb hq' hr').elim rp rq

/-- Pull the two-circle obstruction back directly from the edge-colour table. -/
theorem no_column {n k : Nat} (g : Colouring n k) (v : Fin 5 ↪ Fin n)
    (a3 : label g (v 0) (v 2) = label g (v 0) (v 3))
    (a4 : label g (v 0) (v 2) = label g (v 0) (v 4))
    (b3 : label g (v 1) (v 2) = label g (v 1) (v 3))
    (b4 : label g (v 1) (v 2) = label g (v 1) (v 4)) : ¬ Realizable g := by
  rintro ⟨p, x, hp, _, edge⟩
  let P := p ∘ v
  have inj : Function.Injective P := hp.comp v.injective
  have radii {i j l : Fin 5} (ij : i ≠ j) (il : i ≠ l)
      (h : label g (v i) (v j) = label g (v i) (v l)) : dist (P l) (P i) = dist (P j) (P i) := by
    have u := realizes_table p g x edge (v i) (v j)
    have w := realizes_table p g x edge (v i) (v l)
    change sqDist (p (v i)) (p (v j)) = (if v i = v j then 0 else x (label g (v i) (v j))) at u
    change sqDist (p (v i)) (p (v l)) = (if v i = v l then 0 else x (label g (v i) (v l))) at w
    rw [if_neg (v.injective.ne ij), h] at u
    rw [if_neg (v.injective.ne il)] at w
    have sq := congrArg Real.sqrt (w.trans u.symm)
    simpa only [P, Function.comp_apply, sqDist, Real.sqrt_sq dist_nonneg, dist_comm (p (v l)) (p (v i)),
      dist_comm (p (v j)) (p (v i))] using sq
  exact no_three (P 0) (P 1) (P 2) (P 3) (P 4) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (radii (by decide) (by decide) a3)
    (radii (by decide) (by decide) a4) (radii (by decide) (by decide) b3)
    (radii (by decide) (by decide) b4)
end Erdos132.SparseCircleRestriction
#print axioms Erdos132.SparseCircleRestriction.no_three
#print axioms Erdos132.SparseCircleRestriction.no_column
