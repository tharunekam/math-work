import TerminalStarIncidences

namespace Erdos132.PinnedAffineRigidity

open Finset Erdos132.CircleIncidence Erdos132.CommonRadiusDirections
open Erdos132.TerminalCircleCover (spectrum)
open Erdos132.TerminalStarIncidences (Pin pins)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Original pinned levels that split into different lengths after the map. -/
noncomputable def broken (A : Finset Plane) (T : Plane → Plane) : Finset (Plane × ℝ) :=
  (A ×ˢ spectrum A).filter (fun p => ∃ x ∈ A, ∃ y ∈ A,
    dist p.1 x=p.2 ∧ dist p.1 y=p.2 ∧ dist (T p.1) (T x)≠dist (T p.1) (T y))

/-- Each certified center/radius pair detects every deformation with
nonscalar squared-distance form, with both compared edges at that center. -/
theorem pins_break (A : Finset Plane) (T : Plane → Plane) (a b c : ℝ)
    (deforms : a≠c ∨ b≠0)
    (measured : ∀ x y : Plane, (dist (T x) (T y))^2=form a b c (x,y)) :
    pins A ⊆ broken A T := by
  classical
  rintro ⟨o,d⟩ member
  obtain ⟨prod,x,hx,y,hy,z,hz,dx,dy,dz,xy,xz,yz⟩ := mem_filter.mp member
  apply mem_filter.mpr
  refine ⟨prod,?_⟩
  by_cases one : dist (T o) (T y)=dist (T o) (T x)
  · by_cases two : dist (T o) (T z)=dist (T o) (T x)
    · have row {v : Plane} (h : dist (T o) (T v)=dist (T o) (T x)) :
          form a b c (o,v)=form a b c (o,x) :=
        (measured o v).symm.trans ((congrArg (fun t : ℝ => t^2) h).trans (measured o x))
      obtain ⟨diagonal,mixed⟩ := gram_lock (o,x) (o,y) (o,z) (dx.trans dy.symm) (dx.trans dz.symm)
        xy xz yz a b c (row one) (row two)
      exact False.elim (deforms.elim (fun ne => ne diagonal) (fun ne => ne mixed))
    · exact ⟨z,hz,x,hx,dz,dx,two⟩
  · exact ⟨y,hy,x,hx,dy,dx,one⟩

theorem robust (A : Finset Plane) (T : Plane → Plane) (a b c : ℝ) (deforms : a≠c ∨ b≠0)
    (measured : ∀ x y : Plane, (dist (T x) (T y))^2=form a b c (x,y)) :
    A.card≤4*((rareDistances A).card+1)+5*(broken A T).card := by
  have sub := card_le_card (pins_break A T a b c deforms measured)
  have n := TerminalStarIncidences.linear A
  omega

/-- A genuine affine map in the same orthonormal plane coordinates used by
the upstream theorem; its translation disappears from the measured distance. -/
theorem robust_affine (A : Finset Plane) (p q r s t v : ℝ)
    (deforms : p^2+r^2≠q^2+s^2 ∨ p*q+r*s≠0) :
    A.card≤4*((rareDistances A).card+1)+5*(broken A
      (fun x => !₂[p*x 0+q*x 1+t,r*x 0+s*x 1+v])).card := by
  apply robust A _ (p^2+r^2) (2*(p*q+r*s)) (q^2+s^2)
  · exact deforms.imp id (fun h => mul_ne_zero (by norm_num) h)
  · intro x y
    change PlanarGram.sqDist _ _=_
    rw [PlanarGram.sqDist_coords]
    change ((p*x 0+q*x 1+t)-(p*y 0+q*y 1+t))^2+
      ((r*x 0+s*x 1+v)-(r*y 0+s*y 1+v))^2 =
      (p^2+r^2)*(x 0-y 0)^2+(2*(p*q+r*s))*(x 0-y 0)*(x 1-y 1)+
      (q^2+s^2)*(x 1-y 1)^2
    ring

/-- At density beyond the quarter threshold, preserving only the equal
distances sharing a center forces orthogonal columns of equal norm. -/
theorem conformal_of_pinned (A : Finset Plane) (few : 4*((rareDistances A).card+1)<A.card)
    (p q r s t v : ℝ)
    (preserved : ∀ o ∈ A, ∀ x ∈ A, ∀ y ∈ A, dist o x=dist o y →
      dist !₂[p*o 0+q*o 1+t,r*o 0+s*o 1+v] !₂[p*x 0+q*x 1+t,r*x 0+s*x 1+v]=
      dist !₂[p*o 0+q*o 1+t,r*o 0+s*o 1+v] !₂[p*y 0+q*y 1+t,r*y 0+s*y 1+v]) :
    p^2+r^2=q^2+s^2 ∧ p*q+r*s=0 := by
  classical
  let T : Plane → Plane := fun x => !₂[p*x 0+q*x 1+t,r*x 0+s*x 1+v]
  have empty : broken A T=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨o,d⟩ member
    obtain ⟨prod,x,hx,y,hy,dx,dy,neq⟩ := mem_filter.mp member
    exact neq (preserved o (mem_product.mp prod).1 x hx y hy (dx.trans dy.symm))
  by_contra not_both
  have deforms : p^2+r^2≠q^2+s^2 ∨ p*q+r*s≠0 := by
    by_cases same : p^2+r^2=q^2+s^2
    · exact Or.inr (fun zero => not_both ⟨same,zero⟩)
    · exact Or.inl same
  have n := robust_affine A p q r s t v deforms
  change A.card≤4*((rareDistances A).card+1)+5*(broken A T).card at n
  rw [empty,card_empty,Nat.mul_zero,Nat.add_zero] at n
  exact (not_le_of_gt few) n

end Erdos132.PinnedAffineRigidity

#print axioms Erdos132.PinnedAffineRigidity.pins_break
#print axioms Erdos132.PinnedAffineRigidity.robust
#print axioms Erdos132.PinnedAffineRigidity.robust_affine
#print axioms Erdos132.PinnedAffineRigidity.conformal_of_pinned
