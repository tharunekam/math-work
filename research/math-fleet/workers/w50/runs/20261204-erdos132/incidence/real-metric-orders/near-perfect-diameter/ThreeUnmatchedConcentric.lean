import ThreeUnmatchedAntipodalDouble
import ThreeUnmatchedPinSpokes

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Three unmatched sites and a common midpoint for the matched diameters
already force the canonical two rare distances, without a regular polygon
hypothesis or an imported density theorem for circles. -/
theorem three_unmatched_concentric_full (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (circle : ∀p∈ends a,dist p O=D/2)
    (allHues : spectrum (ends a)=spectrum S) :
    2≤(rareDistances S).card := by
  classical
  by_contra! fail
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨count,_,_,_,abundant⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
  have high (c : ℝ) (hc : c∈(spectrum S).erase D) : S.card<pairMultiplicity S c := (abundant c hc).1
  let i : Fin m := ⟨0,by omega⟩
  have sep : a (i,false)≠a (i,true) := fun eq=>Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr sep
  have Dmem : D∈spectrum S := mem_image.mpr ⟨(a (i,false),a (i,true)),
    mem_offDiag.mpr ⟨inside _,inside _,sep⟩,pairs i⟩
  have cov := covered_ends pairs
  have antipodes (p : Plane) (hp : p∈ends a) : O+O-p∈ends a := by
    obtain ⟨q,hq,diam⟩ := cov p hp
    have h := opposite_distance_sum q p O
    rw [dist_comm q p,diam,circle p hp,circle q hq] at h
    have zero : dist q (O+O-p)^2=0 := by nlinarith only [h]
    have eq : q=O+O-p := dist_eq_zero.mp (by simpa using zero)
    exact eq ▸ hq
  have H : AntipodalCore S (ends a) O D m :=
    ⟨dp,ends_subset inside,ends_card a,(by rw [card_erase_of_mem Dmem,count]),allHues,circle,antipodes,cov,upper⟩
  by_cases complete : ∀x∈S,∃q∈S,dist x q=D
  · have low := Erdos132.DiametralSites.linear_bound upper complete
    omega
  push_neg at complete
  obtain ⟨x,xs,xf⟩ := complete
  by_cases noncentral : ∃w∈S,w≠O ∧ ∀q∈S,dist w q≠D
  · obtain ⟨w,ws,wo,wf⟩ := noncentral
    by_cases freeCenter : O∈S ∧ ∀q∈S,dist O q≠D
    · exact H.not_two_free (by omega) size high freeCenter.1 freeCenter.2 ws wf wo
    · apply H.not_one_free (by omega) size high ws wf
      intro y ys yf
      have yo : y≠O := by
        intro eq
        exact freeCenter ⟨eq ▸ ys,eq ▸ yf⟩
      exact H.free_unique_off_center (by omega) ys ws yf wf yo wo
  · have each (y : Plane) (ys : y∈S) (yf : ∀q∈S,dist y q≠D) : y=O := by
      by_contra ne
      exact noncentral ⟨y,ys,ne,yf⟩
    exact H.not_one_free (by omega) size high xs xf (fun y ys yf=>(each y ys yf).trans (each x xs xf).symm)

/-- For six or more matched diameters the core already accounts for every
global hue in a hypothetical one-rare configuration. -/
theorem three_unmatched_concentric (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (circle : ∀p∈ends a,dist p O=D/2) :
    2≤(rareDistances S).card := by
  by_contra! fail
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨same,_⟩ := three_unmatched_core_spectrum S m many size D a inside pairs upper scarce
  have enough := three_unmatched_concentric_full S m (by omega) size D a inside pairs upper O circle same
  omega

/-- In every remaining three-unmatched configuration the m−1 largest squared
short lengths have mean above half the squared global diameter. -/
theorem three_unmatched_necessary_mean (S : Finset Plane) (m : ℕ) (many : 7≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (r : ℝ) (smallest : ∀c∈(spectrum S).erase D,r^2≤c^2) :
    ((m-1 : ℕ):ℝ)*D^2 < 2*((∑c∈(spectrum S).erase D,c^2)-r^2) := by
  apply three_unmatched_short_square_mean S m many size D a inside pairs upper scarce _ r smallest
  rintro ⟨O,circle⟩
  have yes := three_unmatched_concentric S m (by omega) size D a inside pairs upper O circle
  omega

/-- The pin defect bound applies unconditionally to a putative one-rare set. -/
theorem three_unmatched_necessary_spokes (S : Finset Plane) (m : ℕ) (many : 6≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1) :
    ((univ : Finset (Fin m)).filter (fun i=>¬((spectrum S).erase D⊆pinSpokes a i))).card≤6 := by
  have noncircle : ¬∃O : Plane,∀p∈ends a,dist p O=D/2 := by
    rintro ⟨O,circle⟩
    have yes := three_unmatched_concentric S m many size D a inside pairs upper O circle
    omega
  exact (three_unmatched_spoke_defects S m (by omega) size D a inside pairs upper scarce noncircle).2

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.three_unmatched_concentric_full
#print axioms Erdos132.NearPerfectMatching.three_unmatched_concentric
#print axioms Erdos132.NearPerfectMatching.three_unmatched_necessary_mean
#print axioms Erdos132.NearPerfectMatching.three_unmatched_necessary_spokes
