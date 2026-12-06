import AffineLockingWitness
import PopularPinnedDistance
import ShearPolynomials

namespace Erdos132.AffineLockingSeven

open Finset Erdos132.CollinearRare
open Erdos132.AffineLockingWitness
open Erdos132.AffineEqualityRigidity (displacement squared)
open Erdos132.PinnedIncidences (neighbors)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Polynomial

private theorem zero_row {A : Finset Plane} {s : Collision} (valid : Valid A s)
    (zeroH : horizontal s=0) (zeroM : mixed s=0) :
    s.1.1-s.1.2=s.2.1-s.2.2 ∨ s.1.1-s.1.2= -(s.2.1-s.2.2) := by
  let u := s.1.1-s.1.2
  let v := s.2.1-s.2.2
  have h : (u 0)^2=(v 0)^2 := sub_eq_zero.mp zeroH
  have m : u 0*u 1=v 0*v 1 := sub_eq_zero.mp zeroM
  have sum := (squared s.1).trans
    ((congrArg (fun d : ℝ => d^2) valid.2.2).trans (squared s.2).symm)
  change (u 0)^2+(u 1)^2=(v 0)^2+(v 1)^2 at sum
  have k : (u 1)^2=(v 1)^2 := by linarith only [sum,h]
  have twice : 2*u 0*u 1=2*v 0*v 1 := by linear_combination 2*m
  apply ShearPolynomials.law_identifies (u:=u) (v:=v)
  unfold ShearPolynomials.law
  rw [k,twice,h]

private theorem small (x y z : Plane) : (points ((x,y),(x,z))).card≤3 := by
  classical
  have eq : points ((x,y),(x,z))=({x,y,z} : Finset Plane) := by
    ext a
    simp only [points,mem_insert,mem_singleton]
    tauto
  rw [eq]
  exact card_le_three

/-- The first nonzero row may be taken from an isosceles triangle, because
three neighbors on one circle cannot all represent one unsigned displacement. -/
theorem pinned_row (A : Finset Plane) (few : (rareDistances A).card<A.card/2) :
    ∃ x y z : Plane, Valid A ((x,y),(x,z)) ∧
      (horizontal ((x,y),(x,z))≠0 ∨ mixed ((x,y),(x,z))≠0) := by
  classical
  obtain ⟨x,hx,d,big⟩ := PopularPinnedDistance.three_neighbors A few
  obtain ⟨y,z,w,hy,hz,hw,yz,yw,zw⟩ := Finset.two_lt_card_iff.mp big
  have edge (v : Plane) (hv : v ∈ neighbors A x d) :
      (x,v) ∈ A.offDiag ∧ dist x v=d := by
    obtain ⟨erase,length⟩ := mem_filter.mp hv
    obtain ⟨vx,vA⟩ := mem_erase.mp erase
    exact ⟨mem_offDiag.mpr ⟨hx,vA,vx.symm⟩,length⟩
  have cert (v : Plane) (hv : v ∈ neighbors A x d) : Valid A ((x,y),(x,v)) :=
    ⟨(edge y hy).1,(edge v hv).1,(edge y hy).2.trans (edge v hv).2.symm⟩
  by_cases a : horizontal ((x,y),(x,z))≠0 ∨ mixed ((x,y),(x,z))≠0
  · exact ⟨x,y,z,cert z hz,a⟩
  by_cases b : horizontal ((x,y),(x,w))≠0 ∨ mixed ((x,y),(x,w))≠0
  · exact ⟨x,y,w,cert w hw,b⟩
  push_neg at a b
  rcases zero_row (cert z hz) a.1 a.2 with eq | opposite
  · exact (yz (by simpa using eq)).elim
  rcases zero_row (cert w hw) b.1 b.2 with eq | eq
  · exact (yw (by simpa using eq)).elim
  have same : -(x-z)= -(x-w) := opposite.symm.trans eq
  exact (zw (by simpa using (neg_inj.mp same))).elim

/-- In at most seven original sites there are two equal-distance comparisons
forcing a scalar Gram matrix. The first comparison always uses a common endpoint. -/
theorem seven_sites (A : Finset Plane) (few : (rareDistances A).card<A.card/2) :
    ∃ B ⊆ A, B.card≤7 ∧ ∃ x y z : Plane, ∃ t : Collision,
      Valid B ((x,y),(x,z)) ∧ Valid B t ∧ determinant ((x,y),(x,z)) t≠0 := by
  classical
  obtain ⟨x,y,z,hs,nonzero⟩ := pinned_row A few
  let s : Collision := ((x,y),(x,z))
  obtain ⟨t,ht,independent⟩ := second_comparison A few s nonzero
  refine ⟨points s ∪ points t,union_subset (inside hs) (inside ht),?_,x,y,z,t,
    on_support hs subset_union_left,on_support ht subset_union_right,independent⟩
  have h := card_union_le (points s) (points t)
  have first : (points s).card≤3 := small x y z
  have second : (points t).card≤4 := card_le_four
  omega

end Erdos132.AffineLockingSeven

#print axioms Erdos132.AffineLockingSeven.pinned_row
#print axioms Erdos132.AffineLockingSeven.seven_sites
