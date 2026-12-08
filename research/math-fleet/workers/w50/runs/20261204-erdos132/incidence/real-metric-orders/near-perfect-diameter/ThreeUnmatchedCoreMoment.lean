import ThreeUnmatchedConcyclicFiveUp
import ThreeUnmatchedCircleDensity
import ConstantDistanceMoment

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.ConstantDistanceMoment (moment center moment_iff)
open Erdos132.PinnedIncidences (deg)
open OMA.S_erdos_132 (rareDistances)

/-- The *nonconcyclic* thirteen-site residual already realizes all six
global colors on its ten matched endpoints. The statement is uniform in m. -/
theorem three_unmatched_core_spectrum_five_up (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    spectrum (ends a)=spectrum S ∧ (spectrum (ends a)).card=m+1 := by
  classical
  let T := ends a
  have nT : T.card=2*m := ends_card a
  have sub : T⊆S := ends_subset inside
  have cap (p : Plane) (hp : p∈T) (q : Plane) (hq : q∈T) : dist p q≤D := upper p (sub hp) q (sub hq)
  have cov := covered_ends pairs
  have lower := Erdos132.DiametralSites.linear_bound cap cov
  rw [Erdos132.DiametralSites.rare_eq_spectrum cap cov,nT] at lower
  have inc := matching_spectrum_mono sub
  have count := card_le_card inc
  have full := (three_unmatched_surplus S m many size D a inside pairs upper scarce).1
  have strict : m<(spectrum T).card := by
    by_contra! few
    obtain ⟨O,R,circle⟩ := extremal_even_circle (m:=m) (by omega) T nT (covered_convexIndependent cap cov) (by omega)
    have enough := three_unmatched_concyclic_five_up S m many size D a inside pairs upper O R circle
    omega
  refine ⟨eq_of_subset_of_card_le inc (by omega),?_⟩
  change (spectrum T).card=m+1
  omega

/-- The moment can be read solely from the ordinary positive color degrees
of the physical endpoint table. -/
theorem matching_moment_rows (T : Finset Plane) (x : Plane) (xt : x∈T) :
    moment T x=∑d∈spectrum T,(deg T x d:ℝ)*d^2 := by
  classical
  have allow (y : Plane) (hy : y∈T.erase x) : dist x y∈spectrum T :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xt,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩,rfl⟩
  calc
    moment T x = ∑y∈T.erase x,dist x y^2 := by
      simpa only [moment,Erdos132.PlanarGram.sqDist,dist_self,zero_pow (by decide : 2≠0),add_zero] using
        (sum_erase_add T (fun y=>dist x y^2) xt).symm
    _ = ∑y∈T.erase x,∑d∈spectrum T,if dist x y=d then d^2 else 0 := by
      apply sum_congr rfl
      intro y hy
      rw [sum_eq_single (dist x y)]
      · simp
      · intro d _ ne;simp [ne.symm]
      · intro no;exact (no (allow y hy)).elim
    _ = ∑d∈spectrum T,∑y∈T.erase x,if dist x y=d then d^2 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [deg,Erdos132.PinnedIncidences.neighbors,nsmul_eq_mul]

/-- A counterexample has two actual matched endpoints with different
degree-weighted squared distance sums. Thus even algebraically balanced
nonidentical color profiles already force the second rare distance. -/
theorem three_unmatched_distinct_weighted_rows (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    ∃x∈ends a,∃y∈ends a,
      (∑d∈spectrum (ends a),(deg (ends a) x d:ℝ)*d^2)≠
      ∑d∈spectrum (ends a),(deg (ends a) y d:ℝ)*d^2 := by
  classical
  by_contra! equal
  let T := ends a
  have count : T.card=2*m := ends_card a
  have live : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,xt⟩ := live
  have radial (y : Plane) (yt : y∈T) : dist y (center T)=dist x (center T) := by
    apply (moment_iff T ⟨x,xt⟩ y x).mp
    rw [matching_moment_rows T y yt,matching_moment_rows T x xt]
    exact equal y yt x xt
  have enough := three_unmatched_concyclic_five_up S m many size D a inside pairs upper
    (center T) (dist x (center T)) radial
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.three_unmatched_core_spectrum_five_up
#print axioms Erdos132.NearPerfectMatching.matching_moment_rows
#print axioms Erdos132.NearPerfectMatching.three_unmatched_distinct_weighted_rows
