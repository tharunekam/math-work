import FourPointSeparated
import Mathlib.Data.Finset.Max

namespace Erdos132.FourPointScaleGap
open Finset Erdos132.FourPointSeparated
open Erdos132.PlanarGram (Plane)
open scoped Classical

private theorem strict_minor {s a b c : ℝ} (ps : 0<s) (sa : s≤a) (sb : s≤b) (sc : s≤c)
    (ab : a≤max b c) (ba : b≤max a c) (ca : c≤max a b) :
    0<4*a*b-(a+b-c)^2-s*c := by
  have ap := ps.trans_le sa
  have bp := ps.trans_le sb
  have cp := ps.trans_le sc
  rcases lt_trichotomy a b with less | eq | greater
  · have bc : b≤c := (le_max_iff.mp ba).resolve_left (not_le_of_gt less)
    have cb : c≤b := by simpa only [max_eq_right less.le] using ca
    obtain rfl := le_antisymm bc cb
    have aa := mul_le_mul_of_nonneg_left less.le ap.le
    have sprod := mul_le_mul_of_nonneg_right sa bp.le
    nlinarith only [aa,sprod,mul_pos ap bp]
  · subst b
    have cc : c≤a := by simpa only [max_self] using ca
    have diff : 0<4*a-c-s := by linarith
    nlinarith only [mul_pos cp diff]
  · have ac : a≤c := (le_max_iff.mp ab).resolve_left (not_le_of_gt greater)
    have cc : c≤a := by simpa only [max_eq_left greater.le] using ca
    obtain rfl := le_antisymm ac cc
    have bb := mul_le_mul_of_nonneg_left greater.le bp.le
    have sprod := mul_le_mul_of_nonneg_right sb ap.le
    nlinarith only [bb,sprod,mul_pos ap bp]

/-- Four distinct Euclidean points cannot carry an ultrametric. The
closest-pair Gram determinant has strictly positive signed factor. -/
theorem not_ultrametric (A : Finset Plane) (size : 3<A.card) : ¬ UltrametricOn A := by
  classical
  intro strong
  have pair : 1<A.card := by omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp pair
  have existsEdge : A.offDiag.Nonempty := ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,pq⟩⟩
  obtain ⟨⟨x,y⟩,edge,least⟩ := A.offDiag.exists_min_image (fun p => dist p.1 p.2) existsEdge
  obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp edge
  have lower {u v : Plane} (hu : u ∈ A) (hv : v ∈ A) (ne : u≠v) : dist x y≤dist u v :=
    least (u,v) (mem_offDiag.mpr ⟨hu,hv,ne⟩)
  have small : ({x,y}:Finset Plane).card<A.card := (card_le_two).trans_lt (by omega)
  obtain ⟨z,hz,outz⟩ := exists_mem_notMem_of_card_lt_card small
  have xz : x≠z := fun same => outz (by simp [← same])
  have yz : y≠z := fun same => outz (by simp [← same])
  have smaller : ({x,y,z}:Finset Plane).card<A.card := (card_le_three).trans_lt size
  obtain ⟨w,hw,outw⟩ := exists_mem_notMem_of_card_lt_card smaller
  have xw : x≠w := fun same => outw (by simp [← same])
  have yw : y≠w := fun same => outw (by simp [← same])
  have zw : z≠w := fun same => outw (by simp [← same])
  have equal_from {v : Plane} (hv : v ∈ A) (xv : x≠v) (yv : y≠v) : dist x v=dist y v := by
    apply le_antisymm
    · simpa only [max_eq_right (lower hy hv yv)] using strong x hx y hy v hv
    · simpa only [dist_comm y x,max_eq_right (lower hx hv xv)] using strong y hy x hx v hv
  have ez := equal_from hz xz yz
  have ew := equal_from hw xw yw
  let s := (dist x y)^2
  let a := (dist x z)^2
  let b := (dist x w)^2
  let c := (dist z w)^2
  have spos : 0<s := pow_pos (dist_pos.mpr xy) _
  have sa : s≤a := pow_le_pow_left₀ dist_nonneg (lower hx hz xz) 2
  have sb : s≤b := pow_le_pow_left₀ dist_nonneg (lower hx hw xw) 2
  have sc : s≤c := pow_le_pow_left₀ dist_nonneg (lower hz hw zw) 2
  have lift {u v t : ℝ} (hu : 0≤u) (h : u≤max v t) :
      u^2≤max (v^2) (t^2) := by
    rcases le_max_iff.mp h with l | r
    · exact le_max_of_le_left (pow_le_pow_left₀ hu l 2)
    · exact le_max_of_le_right (pow_le_pow_left₀ hu r 2)
  have one : a≤max b c := lift dist_nonneg
    (by simpa only [dist_comm w z] using strong x hx w hw z hz)
  have two : b≤max a c := lift dist_nonneg (strong x hx z hz w hw)
  have three : c≤max a b := lift dist_nonneg
    (by simpa only [dist_comm z x] using strong z hz x hx w hw)
  have positive := strict_minor spos sa sb sc one two three
  have gram := PlanarGram.gram_eq_zero x y z w
  change PlanarGram.gramPolynomial s a b ((dist y z)^2) ((dist y w)^2) c=0 at gram
  rw [← ez,← ew] at gram
  change (2*s)*(2*a)*(2*b)+2*(s+a-a)*(s+b-b)*(a+b-c)
    -(2*s)*(a+b-c)^2-(2*a)*(s+b-b)^2-(2*b)*(s+a-a)^2=0 at gram
  rw [FourPointScaleAlgebra.closest_pair_factor] at gram
  exact (mul_ne_zero (mul_ne_zero (by norm_num) spos.ne') positive.ne') gram

/-- Every four distinct points in the plane realize two distinct lengths
in one open factor-two interval. -/
theorem close_lengths (A : Finset Plane) (size : 3<A.card) :
    ∃ s ∈ lengths A, ∃ t ∈ lengths A, s<t ∧ t<2*s := by
  classical
  by_contra absent
  have gap : Separated A := by
    intro s hs t ht lt
    exact le_of_not_gt (fun near => absent ⟨s,hs,t,ht,lt,near⟩)
  exact not_ultrametric A size (ultra_of_separated A size gap)

end Erdos132.FourPointScaleGap

#print axioms Erdos132.FourPointScaleGap.not_ultrametric
#print axioms Erdos132.FourPointScaleGap.close_lengths
