import ThreeUnmatchedCoreMoment

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane)
open Erdos132.ConstantDistanceMoment (moment center moment_sub)
open OMA.S_erdos_132 (rareDistances)

/-- The ordering of the squared-distance sums coincides with the ordering
of actual distances to the centroid. -/
theorem matching_moment_le_iff (T : Finset Plane) (live : T.Nonempty) (p q : Plane) :
    moment T p≤moment T q ↔ dist p (center T)≤dist q (center T) := by
  have eq := moment_sub T live p q
  change moment T p-moment T q=(T.card:ℝ)*(dist p (center T)^2-dist q (center T)^2) at eq
  have pos : 0<(T.card:ℝ) := by exact_mod_cast card_pos.mpr live
  constructor
  · intro small
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    by_contra! wide
    have h := mul_pos pos (sub_pos.mpr wide)
    linarith only [h,eq,small]
  · intro small
    have diff := sub_nonpos.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr small)
    have h := mul_nonpos_of_nonneg_of_nonpos pos.le diff
    linarith only [h,eq]

/-- Every farthest shell of the matched endpoints about an arbitrary pivot
is bounded in a one-rare configuration. The exceptional half-diameter
radius would force all matched endpoints onto that same circle. -/
theorem three_unmatched_outer_shell (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (O : Plane) (R : ℝ) (bound : ∀t∈ends a,dist O t≤R) :
    D<2*R ∧ 2*(S.filter (fun z=>dist O z=R)).card≤3*m+6 := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  have tri := dist_triangle (a (i,false)) O (a (i,true))
  rw [pairs i,dist_comm (a (i,false)) O] at tri
  have left := bound (a (i,false)) (end_mem a _)
  have right := bound (a (i,true)) (end_mem a _)
  have weak : D≤2*R := by linarith only [tri,left,right]
  have diff : D≠2*R := by
    intro eq
    have cov := covered_ends pairs
    have all (p : Plane) (hp : p∈ends a) : dist p O=R := by
      obtain ⟨q,hq,hit⟩ := cov p hp
      have tan := dist_triangle p O q
      rw [hit,eq] at tan
      have first := bound p hp
      rw [dist_comm O p] at first
      linarith only [tan,first,bound q hq]
    have two := three_unmatched_concyclic_five_up S m many size D a inside pairs upper O R all
    omega
  exact ⟨lt_of_le_of_ne weak diff,three_unmatched_noncentral_circle_cap S m many size D a inside pairs
    upper scarce _ (filter_subset _ _) O R (fun z hz=>(mem_filter.mp hz).2) diff⟩

/-- No more than (3m+6)/2 matched endpoint rows can share the largest
squared-distance moment in the nonconcyclic residual. -/
theorem three_unmatched_maximal_moments (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    2*((ends a).filter (fun p=>∀q∈ends a,moment (ends a) q≤moment (ends a) p)).card≤3*m+6 := by
  classical
  let T := ends a
  let M := T.filter (fun p=>∀q∈T,moment T q≤moment T p)
  change 2*M.card≤3*m+6
  rcases M.eq_empty_or_nonempty with empty|liveM
  · rw [empty,card_empty];omega
  obtain ⟨p,hp⟩ := liveM
  obtain ⟨pt,maxP⟩ := mem_filter.mp hp
  have liveT : T.Nonempty := ⟨p,pt⟩
  let O := center T
  let R := dist p O
  have bound (q : Plane) (hq : q∈T) : dist O q≤R := by
    rw [dist_comm O q]
    exact (matching_moment_le_iff T liveT q p).mp (maxP q hq)
  have circle : M⊆S.filter (fun z=>dist O z=R) := by
    intro z hz
    obtain ⟨zt,maxZ⟩ := mem_filter.mp hz
    have rev := (matching_moment_le_iff T liveT p z).mp (maxZ p pt)
    have upperZ := bound z zt
    rw [dist_comm O z] at upperZ
    have radius : dist O z=R := (dist_comm O z).trans (le_antisymm upperZ rev)
    exact mem_filter.mpr ⟨ends_subset inside zt,radius⟩
  have width := (three_unmatched_outer_shell S m many size D a inside pairs upper scarce O R bound).2
  have le := card_le_card circle
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.matching_moment_le_iff
#print axioms Erdos132.NearPerfectMatching.three_unmatched_outer_shell
#print axioms Erdos132.NearPerfectMatching.three_unmatched_maximal_moments
