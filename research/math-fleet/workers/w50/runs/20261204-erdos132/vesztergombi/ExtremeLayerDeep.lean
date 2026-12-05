/- Append after ExtremeLayerSupport.lean. -/
namespace Erdos132.ExtremeLayerSupport

open Finset Erdos132.RankOneInner
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (card_sub_two_le_two_mul_sq dist_pos_of_mem_image multiplicity_pos
  peel_iter_subset topK_card upper_rank_ge_of_mem_peel)
open scoped Classical

noncomputable def deep (A : Finset Plane) : Finset Plane :=
  (fun S : Finset Plane => S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A

noncomputable def surface (A : Finset Plane) : Finset Plane := A \ deep A

/-- The existing onion rank comparison places both endpoints of every
diameter or second-distance edge in the first two convex layers. -/
theorem surface_support {A : Finset Plane} {d : ℝ} (rank : (upper A d).card ≤ 1) :
    Supports A (surface A) d := by
  intro x hx y hy eq
  have outside (p q : Plane) (hp : p ∈ A) (hq : q ∈ A) (pq : dist p q=d) :
      p ∈ surface A := by
    apply mem_sdiff.mpr
    refine ⟨hp,?_⟩
    intro inner
    have bigger := upper_rank_ge_of_mem_peel A 2 inner hq
    rw [pq] at bigger
    change 2 ≤ (upper A d).card at bigger
    omega
  exact ⟨outside x y hx hy eq,outside y x hy hx ((dist_comm y x).trans eq)⟩

theorem multiplicity_surface_extreme {A : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper A d).card ≤ 1) :
    pairMultiplicity A d ≤ (surface A).card +
      (((surface A).filter (fun x => 2 ≤ (neighbors A d x).card)) ∩ extremeSites A).card :=
  multiplicity_support_extreme hd rank sdiff_subset (surface_support rank)

/-- If a top-two length has multiplicity larger than |A|, more extreme
sites of degree at least two meet the support than there are deep sites. -/
theorem deep_lt_marked_of_popular {A : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rank : (upper A d).card ≤ 1) (popular : A.card < pairMultiplicity A d) :
    (deep A).card <
      (((surface A).filter (fun x => 2 ≤ (neighbors A d x).card)) ∩ extremeSites A).card := by
  have bound := multiplicity_surface_extreme hd rank
  have part : (surface A).card+(deep A).card=A.card :=
    card_sdiff_add_card_eq_card (peel_iter_subset A 2)
  omega

/-- Whenever the deep interior contains at least as many sites as the
extreme sites of A, each of the two longest distances has multiplicity
at most |A|. Extremity here means exclusion from the convex hull after
deleting the site, so collinear boundary sites are treated exactly as in
the upstream onion operation. -/
theorem rank_one_rare {A : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper A d).card ≤ 1) (hull : (extremeSites A).card ≤ (deep A).card) :
    pairMultiplicity A d ≤ A.card := by
  have bound := multiplicity_surface_extreme hd rank
  have marked :
      (((surface A).filter (fun x => 2 ≤ (neighbors A d x).card)) ∩ extremeSites A).card ≤
        (extremeSites A).card := card_le_card (fun _ h => (mem_inter.mp h).2)
  have part : (surface A).card+(deep A).card=A.card :=
    card_sdiff_add_card_eq_card (peel_iter_subset A 2)
  omega

/-- The two largest realized distances witness the first rare-distance
assertion in every configuration with at least two lengths and at least
as many deep sites as extreme sites. -/
theorem two_rare_of_outer_le_deep (A : Finset Plane)
    (hD : 2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card)
    (hull : (extremeSites A).card ≤ (deep A).card) : 2 ≤ (rareDistances A).card := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let Top := D.filter (fun d => (D.filter (fun r => d<r)).card<2)
  have contained : Top ⊆ rareDistances A := by
    intro d h
    obtain ⟨realized,r⟩ := mem_filter.mp h
    have rank : (upper A d).card ≤ 1 := by
      change (D.filter (fun e => d<e)).card ≤ 1
      omega
    exact mem_filter.mpr ⟨realized,multiplicity_pos realized,
      rank_one_rare (dist_pos_of_mem_image realized) rank hull⟩
  calc
    2 = Top.card := (topK_card D hD).symm
    _ ≤ (rareDistances A).card := card_le_card contained

private theorem two_lengths_of_five (A : Finset Plane) (size : 5 ≤ A.card) :
    2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  change 2 ≤ D.card
  have hsq : A.card - 2 ≤ 2 * D.card^2 := card_sub_two_le_two_mul_sq A (by omega)
  by_contra! small
  have one : D.card ≤ 1 := by omega
  have oneSq : D.card^2 ≤ 1 := by nlinarith
  omega

theorem two_rare_from_five (A : Finset Plane) (size : 5 ≤ A.card)
    (hull : (extremeSites A).card ≤ (deep A).card) : 2 ≤ (rareDistances A).card :=
  two_rare_of_outer_le_deep A (two_lengths_of_five A size) hull

/-- A counterexample with at least five sites must have a popular
second-largest realized length whose repeated extreme sites outnumber
all sites remaining after two convex peels. -/
theorem critical_second_of_few_rare (A : Finset Plane) (size : 5 ≤ A.card)
    (few : (rareDistances A).card ≤ 1) :
    ∃ d ∈ A.offDiag.image (fun p => dist p.1 p.2), (upper A d).card=1 ∧
      A.card < pairMultiplicity A d ∧ (deep A).card <
        (((surface A).filter (fun x => 2 ≤ (neighbors A d x).card)) ∩ extremeSites A).card := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let Top := D.filter (fun d => (D.filter (fun r => d<r)).card<2)
  have count : Top.card=2 := topK_card D (two_lengths_of_five A size)
  have missing : ∃ d ∈ Top, d ∉ rareDistances A := by
    by_contra! sub
    have wrong := card_le_card (show Top ⊆ rareDistances A from fun d hd => sub d hd)
    omega
  obtain ⟨d,dt,nr⟩ := missing
  obtain ⟨realized,r⟩ := mem_filter.mp dt
  have pos := dist_pos_of_mem_image realized
  have rank : (upper A d).card ≤ 1 := by
    change (D.filter (fun e => d<e)).card ≤ 1
    omega
  have popular : A.card < pairMultiplicity A d := by
    by_contra! small
    exact nr (mem_filter.mpr ⟨realized,multiplicity_pos realized,small⟩)
  have exactRank : (upper A d).card=1 := by
    by_contra ne
    have zero : (upper A d).card ≤ 0 := by omega
    have dia := OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank A pos zero
    have small : pairMultiplicity A d ≤ A.card := by simpa using dia
    omega
  exact ⟨d,realized,exactRank,popular,deep_lt_marked_of_popular pos rank popular⟩

end Erdos132.ExtremeLayerSupport
#print axioms Erdos132.ExtremeLayerSupport.surface_support
#print axioms Erdos132.ExtremeLayerSupport.multiplicity_surface_extreme
#print axioms Erdos132.ExtremeLayerSupport.deep_lt_marked_of_popular
#print axioms Erdos132.ExtremeLayerSupport.rank_one_rare
#print axioms Erdos132.ExtremeLayerSupport.two_rare_from_five
#print axioms Erdos132.ExtremeLayerSupport.critical_second_of_few_rare
