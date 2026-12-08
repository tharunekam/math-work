import AntipodalObserverShell
import NineCircleShortChord

noncomputable section
namespace Erdos132.NearPerfectGeometry
open Finset
open scoped Classical

/-- Inserting one interior point into a finite symmetric set gives a
symmetric set only if that point is the original center of symmetry. -/
theorem one_inserted_reflection (A : Finset ℝ) (a K L : ℝ) (newPoint : a∉A)
    (lo : ∃x∈A,x<a) (hi : ∃y∈A,a<y) (original : ∀z∈A,K-z∈A)
    (extended : ∀z∈insert a A,L-z∈insert a A) : K=2*a := by
  obtain ⟨x,hx,xa⟩ := lo
  obtain ⟨y,hy,ay⟩ := hi
  have live : A.Nonempty := ⟨x,hx⟩
  let low := A.min' live
  let high := A.max' live
  have lm : low∈A := min'_mem _ _
  have hm : high∈A := max'_mem _ _
  have oldLo (v : ℝ) (hv : v∈A) : low≤v := min'_le _ _ hv
  have oldHi (v : ℝ) (hv : v∈A) : v≤high := le_max' _ _ hv
  have bounds (v : ℝ) (hv : v∈insert a A) : low≤v ∧ v≤high := by
    rcases mem_insert.mp hv with eq|old
    · rw [eq]
      exact ⟨(oldLo x hx).trans xa.le,ay.le.trans (oldHi y hy)⟩
    · exact ⟨oldLo v old,oldHi v old⟩
  have klo := oldLo _ (original high hm)
  have khi := oldHi _ (original low lm)
  have llo := (bounds _ (extended high (mem_insert_of_mem hm))).1
  have lhi := (bounds _ (extended low (mem_insert_of_mem lm))).2
  have same : L=K := by linarith
  have image := extended a (mem_insert_self _ _)
  rw [same] at image
  rcases mem_insert.mp image with fixed|inside
  · linarith
  · have again := original _ inside
    have e : K-(K-a)=a := by ring
    exact (newPoint (e ▸ again)).elim

/-- On an antipodal circle, a noncentral observer induces a reflection of
its exact squared spoke palette. An extra squared spoke equal to the
radius squared is impossible if all old short squares are complementary. -/
theorem antipodal_radius_cannot_be_only_new (T : Finset Plane) (O x : Plane) (R : ℝ) (pos : 0<R)
    (circle : ∀z∈T,dist z O=R) (opposite : ∀z∈T,O+O-z∈T) (A : Finset ℝ)
    (newRadius : R^2∉A) (smallChord : ∃c∈A,c<R^2)
    (old : ∀c∈A,(2*R)^2-c∈A) (size : T.card=2*(insert (R^2) A).card)
    (spokes : ∀z∈T,dist z x^2∈insert (R^2) A) : x=O := by
  classical
  by_contra xo
  let B := insert (R^2) A
  have fib := saturated_fibers T B (fun z=>dist z x^2) spokes size
    (fun c _=>circle_fiber_le_two T O x R c xo circle)
  let L := 2*(dist x O^2+R^2)
  have symm (c : ℝ) (hc : c∈B) : L-c∈B := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<(T.filter (fun z=>dist z x^2=c)).card by rw [fib c hc];decide)
    obtain ⟨zt,hit⟩ := mem_filter.mp hz
    have eq := opposite_distance_sum x z O
    rw [dist_comm x z,hit,circle z zt,dist_comm x (O+O-z)] at eq
    have v : L-c=dist (O+O-z) x^2 := by dsimp only [L];linarith only [eq]
    rw [v]
    exact spokes _ (opposite z zt)
  obtain ⟨c,hc,small⟩ := smallChord
  have big : ∃d∈A,R^2<d := ⟨_,old c hc,by nlinarith only [small,sq_pos_of_pos pos]⟩
  have err := one_inserted_reflection A (R^2) ((2*R)^2) L newRadius ⟨c,hc,small⟩ big old symm
  nlinarith only [err,sq_pos_of_pos pos]

end Erdos132.NearPerfectGeometry
#print axioms Erdos132.NearPerfectGeometry.one_inserted_reflection
#print axioms Erdos132.NearPerfectGeometry.antipodal_radius_cannot_be_only_new
