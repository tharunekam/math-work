import DiameterMatchingCrossings
import Mathlib.Tactic.LinearCombination

namespace Erdos132.TwelveCappedDeletion
open Finset Erdos132.PlanarGram
open Erdos132.DiameterMatchingCrossings (side separate)

private theorem orthogonal_frame {a b c d x y : ℝ}
    (v : 0<a^2+b^2) (w : 0<c^2+d^2)
    (vw : a*c+b*d=0) (vz : a*x+b*y=0) (wz : c*x+d*y=0) : x=0 ∧ y=0 := by
  have area : (a*d-b*c)^2=(a^2+b^2)*(c^2+d^2) := by
    linear_combination -(a*c+b*d)*vw
  have det : a*d-b*c≠0 := by
    intro eq
    rw [eq,zero_pow (by decide : 2≠0)] at area
    exact (mul_pos v w).ne area.symm
  have zx : (a*d-b*c)*x=0 := by linear_combination d*vz-b*wz
  have zy : (a*d-b*c)*y=0 := by linear_combination a*wz-c*vz
  exact ⟨(mul_eq_zero.mp zx).resolve_left det,(mul_eq_zero.mp zy).resolve_left det⟩

/-- The two common equidistant neighbours are opposite across the midpoint
of the two distinct centres. The four points need not be assumed convex. -/
theorem opposite_sums {o u s t : Plane} {d : ℝ} (ou : o≠u) (st : s≠t)
    (os : dist o s=d) (ot : dist o t=d) (us : dist u s=d) (ut : dist u t=d) :
    (o 0+u 0=s 0+t 0) ∧ (o 1+u 1=s 1+t 1) := by
  have eqsq {a b : Plane} (e : dist a b=d) :
      (a 0-b 0)^2+(a 1-b 1)^2=d^2 := by
    rw [←Erdos132.DiameterArc.dist_sq_coords,e]
  have pos {a b : Plane} (ne : a≠b) : 0<(a 0-b 0)^2+(a 1-b 1)^2 := by
    rw [←Erdos132.DiameterArc.dist_sq_coords]
    exact sq_pos_of_pos (dist_pos.mpr ne)
  let a := o 0-u 0
  let b := o 1-u 1
  let c := s 0-t 0
  let e := s 1-t 1
  let x := o 0+u 0-s 0-t 0
  let y := o 1+u 1-s 1-t 1
  have A := eqsq os
  have B := eqsq ot
  have C := eqsq us
  have E := eqsq ut
  have vw : a*c+b*e=0 := by
    dsimp [a,b,c,e]
    linear_combination (-A+B+C-E)/2
  have vz : a*x+b*y=0 := by
    dsimp [a,b,x,y]
    linear_combination (A+B-C-E)/2
  have wz : c*x+e*y=0 := by
    dsimp [c,e,x,y]
    linear_combination (-A+B-C+E)/2
  obtain ⟨hx,hy⟩ := orthogonal_frame (pos ou) (pos st) vw vz wz
  dsimp [x,y] at hx hy
  exact ⟨by linarith,by linarith⟩

private theorem incompatible_sides {s t o u : ℝ} (sum : o+u=s+t)
    (so : s*o<0) (su : s*u<0) (to_ : t*o<0) : False := by
  rcases mul_neg_iff.mp so with ⟨_,_⟩|⟨_,_⟩ <;>
    rcases mul_neg_iff.mp su with ⟨_,_⟩|⟨_,_⟩ <;>
    rcases mul_neg_iff.mp to_ with ⟨_,_⟩|⟨_,_⟩ <;> linarith

/-- Two diameter graphs on one common set cannot both contain the same
edge disjoint from two common diameter neighbours of their different extra sites. -/
theorem no_shared_edge {S : Finset Plane} {o u s t v w : Plane} {d : ℝ}
    (ou : o≠u) (st : s≠t) (hs : s∈S) (ht : t∈S) (hv : v∈S) (hw : w∈S)
    (oS : o∉S) (uS : u∉S)
    (sv : s≠v) (sw : s≠w) (tv : t≠v) (tw : t≠w)
    (os : dist o s=d) (ot : dist o t=d) (us : dist u s=d) (ut : dist u t=d)
    (vw : dist v w=d)
    (upperO : ∀ a∈insert o S,∀ b∈insert o S,dist a b≤d)
    (upperU : ∀ a∈insert u S,∀ b∈insert u S,dist a b≤d) : False := by
  classical
  have ov : o≠v := fun eq => oS (eq.symm ▸ hv)
  have ow : o≠w := fun eq => oS (eq.symm ▸ hw)
  have uv : u≠v := fun eq => uS (eq.symm ▸ hv)
  have uw : u≠w := fun eq => uS (eq.symm ▸ hw)
  have cutSO := separate (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw)
    (Finset.mem_insert_of_mem hs) (Finset.mem_insert_self o S) vw
    ((dist_comm _ _).trans os) sv sw ov ow upperO
  have cutSU := separate (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw)
    (Finset.mem_insert_of_mem hs) (Finset.mem_insert_self u S) vw
    ((dist_comm _ _).trans us) sv sw uv uw upperU
  have cutTO := separate (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw)
    (Finset.mem_insert_of_mem ht) (Finset.mem_insert_self o S) vw
    ((dist_comm _ _).trans ot) tv tw ov ow upperO
  obtain ⟨ex,ey⟩ := opposite_sums ou st os ot us ut
  have balanced : side v w o+side v w u=side v w s+side v w t := by
    unfold side
    linear_combination (w 0-v 0)*ey-(w 1-v 1)*ex
  exact incompatible_sides balanced cutSO cutSU cutTO

end Erdos132.TwelveCappedDeletion
#print axioms Erdos132.TwelveCappedDeletion.opposite_sums
#print axioms Erdos132.TwelveCappedDeletion.no_shared_edge
