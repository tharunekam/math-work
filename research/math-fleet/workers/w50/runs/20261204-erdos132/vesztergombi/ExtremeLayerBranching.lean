/- Append after ExtremeLayerDeep.lean and WeightedNeighborDegrees.lean. -/
namespace Erdos132.ExtremeLayerSupport

open Finset Erdos132.RankOneInner
open Erdos132.OuterFanCharge (TopTwo)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (peel_iter_subset dist_pos_of_mem_image)
open scoped Classical

/-- Sites with at least k neighbors of the given length that themselves
have degree at least two. All degrees are taken in A. -/
noncomputable def branchingSites (A T : Finset Plane) (d : ℝ) (k : ℕ) : Finset Plane :=
  T.filter (fun x => k ≤ ((neighbors A d x).filter (fun y => 2 ≤ (neighbors A d y).card)).card)

private theorem inner_core_degree {A : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rank : (upper A d).card ≤ 1) {x : Plane} (hx : x ∈ A) (inside : Inner A x) :
    ((neighbors A d x).filter (fun y => 2 ≤ (neighbors A d y).card)).card ≤ 2 := by
  classical
  let C := (neighbors A d x).filter (fun y => 2 ≤ (neighbors A d y).card)
  change C.card ≤ 2
  by_contra! many
  have sub : C ⊆ neighbors A d x := filter_subset _ _
  obtain ⟨y,hy,leaf⟩ := Erdos132.InnerBoundaryLeaf.subset_has_leaf hd rank hx inside sub (by omega)
  have degree : 2 ≤ (neighbors A d y).card := (mem_filter.mp hy).2
  rw [leaf,card_singleton] at degree
  omega

theorem branching_sites_extreme {A T : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rank : (upper A d).card ≤ 1) (sub : T ⊆ A) {k : ℕ} (hk : 3 ≤ k) :
    branchingSites A T d k ⊆ extremeSites A := by
  intro x hx
  obtain ⟨xt,many⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨sub xt,?_⟩
  intro inside
  have few := inner_core_degree hd rank (sub xt) inside
  omega

private theorem top_two_exists {A : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rank : (upper A d).card ≤ 1) : ∃ D, TopTwo A d D := by
  classical
  rcases (upper A d).eq_empty_or_nonempty with empty | ⟨D,memD⟩
  · have le (x : Plane) (xs : x ∈ A) (y : Plane) (ys : y ∈ A) : dist x y ≤ d := by
      by_contra! longer
      have h := realized_upper xs ys longer hd
      simp [empty] at h
    refine ⟨d+1,hd,by linarith,?_,?_⟩
    · intro x xs y ys
      have h := le x xs y ys
      linarith
    · intro x xs y ys h
      exact (not_lt_of_ge (le x xs y ys) h).elim
  · have larger (x : Plane) (xs : x ∈ A) (y : Plane) (ys : y ∈ A) (h : d < dist x y) :
        dist x y = D := card_le_one.mp rank _ (realized_upper xs ys h hd) _ memD
    have strict : d < D := (mem_filter.mp memD).2
    refine ⟨D,hd,strict,?_,larger⟩
    intro x xs y ys
    by_cases h : d < dist x y
    · exact (larger x xs y ys h).le
    · exact (le_of_not_gt h).trans strict.le

/-- Twice the unoriented multiplicity is at most twice the number of sites
in the support, plus one per degree-three and one per degree-four branching
event. Both kinds of events require an extreme site. -/
theorem twice_multiplicity_le_branching {A T : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rank : (upper A d).card ≤ 1) (sub : T ⊆ A) (supp : Supports A T d) :
    2*pairMultiplicity A d ≤ 2*T.card + (branchingSites A T d 3).card +
      (branchingSites A T d 4).card := by
  classical
  obtain ⟨D,top⟩ := top_two_exists hd rank
  let N := neighbors A d
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have suppE : ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T ∧ e.2 ∈ N e.1 := by
    rintro ⟨x,y⟩ he
    obtain ⟨off,dy⟩ := mem_filter.mp he
    obtain ⟨xs,ys,_⟩ := mem_offDiag.mp off
    obtain ⟨xt,yt⟩ := supp x xs y ys dy
    exact ⟨xt,yt,mem_filter.mpr ⟨ys,(dist_comm y x).trans dy⟩⟩
  have sym : ∀ x ∈ T, ∀ y ∈ T, y ∈ N x → x ∈ N y := by
    intro x xt y _ adj
    exact mem_filter.mpr ⟨sub xt,(dist_comm x y).trans (mem_filter.mp adj).2⟩
  have cap : ∀ x ∈ T, ((N x).filter (fun y => 2 ≤ (N y).card)).card ≤ 4 := by
    intro x xt
    by_cases inside : Inner A x
    · exact (inner_core_degree hd rank (sub xt) inside).trans (by decide)
    · exact (card_le_card (degree_two_sub d x)).trans (outer_nonleaf_degree top (sub xt) inside)
  have edges := Erdos132.WeightedNeighbors.card_arcs_refined T N E suppE sym cap
  change E.card ≤ 2*T.card + (branchingSites A T d 3).card + (branchingSites A T d 4).card at edges
  change 2*(E.card/2) ≤ _
  omega

/-- In a counterexample the third and fourth nonleaf neighbors of the
second-distance graph must contribute at least two more directed arcs than
twice the number of deep sites. Such neighbors can only occur at extremes. -/
theorem critical_branching_of_few_rare (A : Finset Plane) (size : 5 ≤ A.card)
    (few : (rareDistances A).card ≤ 1) :
    ∃ d ∈ A.offDiag.image (fun p => dist p.1 p.2), (upper A d).card=1 ∧
      A.card < pairMultiplicity A d ∧ 2*(deep A).card+2 ≤
        (branchingSites A (surface A) d 3).card + (branchingSites A (surface A) d 4).card := by
  obtain ⟨d,realized,rank,popular,_⟩ := critical_second_of_few_rare A size few
  have bound := twice_multiplicity_le_branching (A:=A) (T:=surface A) (dist_pos_of_mem_image realized) rank.le
    sdiff_subset (surface_support rank.le)
  have part : (surface A).card + (deep A).card = A.card :=
    card_sdiff_add_card_eq_card (peel_iter_subset A 2)
  exact ⟨d,realized,rank,popular,by omega⟩

end Erdos132.ExtremeLayerSupport
#print axioms Erdos132.ExtremeLayerSupport.branching_sites_extreme
#print axioms Erdos132.ExtremeLayerSupport.twice_multiplicity_le_branching
#print axioms Erdos132.ExtremeLayerSupport.critical_branching_of_few_rare
