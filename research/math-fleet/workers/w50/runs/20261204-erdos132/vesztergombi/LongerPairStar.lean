/- Append after ExtremeLayerDeep.lean. -/
namespace Erdos132.ExtremeLayerSupport
open Finset Erdos132.RankOneInner
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open OMA.R_erdos_132_R2 (exists_sandwich_of_three_on_circle three_neighbor_gt
  offDiag_dist_card_le_of_upper_rank peel_iter_subset dist_pos_of_mem_image)
open scoped Classical

/-- Every pair whose length exceeds d is incident to a. -/
def LongerStar (A : Finset Plane) (d : ℝ) (a : Plane) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, d < dist x y → x = a ∨ y = a

/-- No site has three nonleaf d-neighbors all of which are within distance
d of every site in A. This applies at every positive realized length. -/
theorem shielded_nonleaf_neighbors {A : Finset Plane} {d : ℝ} (hd : 0 < d) (a : Plane) :
    ((neighbors A d a).filter (fun x => 2 ≤ (neighbors A d x).card ∧
       ∀ y ∈ A, dist y x ≤ d)).card ≤ 2 := by
  classical
  let F := (neighbors A d a).filter (fun x => 2 ≤ (neighbors A d x).card ∧
       ∀ y ∈ A, dist y x ≤ d)
  change F.card ≤ 2
  by_contra! many
  have blue : ∀ x ∈ F, dist x a = d := fun x hx =>
    (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨x,hx,b,hb,z,hz,left,right⟩ :=
    exists_sandwich_of_three_on_circle hd F (by omega) blue
  have only : neighbors A d b ⊆ {a} := by
    intro w hw
    obtain ⟨ws,wb⟩ := mem_filter.mp hw
    apply mem_singleton.mpr
    by_contra ne
    rcases three_neighbor_gt hd (blue x hx) (blue b hb) (blue z hz) wb ne left right with wx | wz
    · exact (not_lt_of_ge ((mem_filter.mp hx).2.2 w ws)) wx
    · exact (not_lt_of_ge ((mem_filter.mp hz).2.2 w ws)) wz
  have near := card_le_card only
  have far := (mem_filter.mp hb).2.1
  rw [card_singleton] at near
  omega

private theorem star_degree {A : Finset Plane} {a : Plane} {d : ℝ} (hd : 0 < d)
    (hub : LongerStar A d a) (minDeg : ∀ x ∈ A, 2 ≤ (neighbors A d x).card) :
    (neighbors A d a).card ≤ 2 := by
  have all : neighbors A d a ⊆ (neighbors A d a).filter (fun x => 2 ≤ (neighbors A d x).card ∧
       ∀ y ∈ A, dist y x ≤ d) := by
    intro x hx
    obtain ⟨xs,xa⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,minDeg x xs,?_⟩
    intro y ys
    by_contra! long
    rcases hub y ys x xs long with ya | eq
    · rw [ya,dist_comm a x,xa] at long
      exact (lt_irrefl d) long
    · rw [eq,dist_self] at xa
      exact (ne_of_gt hd) xa.symm
  exact (card_le_card all).trans (shielded_nonleaf_neighbors hd a)

private theorem diameter_arcs {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (cap : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d) :
    (S.offDiag.filter (fun p => dist p.1 p.2=d)).card ≤ 2*S.card := by
  classical
  have empty : upper S d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨image,gt⟩ := mem_filter.mp hr
    obtain ⟨⟨x,y⟩,off,eq⟩ := mem_image.mp image
    obtain ⟨xs,ys,_⟩ := mem_offDiag.mp off
    change dist x y = r at eq
    exact (not_lt_of_ge (cap x xs y ys)) (gt.trans_eq eq.symm)
  have rank : (upper S d).card ≤ 0 := by simp [empty]
  simpa using offDiag_dist_card_le_of_upper_rank S.card S d 0 rfl hd rank

/-- Removing a single common endpoint of all longer pairs turns the
remaining configuration into a set of diameter at most d. The possible
excess of a d-length above the number of sites is at most one. -/
theorem multiplicity_le_card_add_one_of_longer_star {A : Finset Plane} {a : Plane} {d : ℝ}
    (hd : 0 < d) (hub : LongerStar A d a) : pairMultiplicity A d ≤ A.card+1 := by
  classical
  let R (x y : Plane) := dist x y=d
  have symm (x y : Plane) (h : R x y) : R y x := (dist_comm y x).trans h
  have eql (U : Finset Plane) (x : Plane) :
      Erdos132.SecondDistanceCore.neighbors R U x = neighbors U d x := by
    ext y
    simp only [Erdos132.SecondDistanceCore.neighbors,neighbors,mem_filter,R]
    rw [dist_comm x y]
  have bound (n : ℕ) : ∀ S ⊆ A, S.card=n →
      (Erdos132.SecondDistanceCore.arcs R S).card ≤ 2*(S.card+1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S sub eq
      have capOn (U : Finset Plane) (inc : U ⊆ S) (absent : a ∉ U) :
          ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ d := by
        intro x hx y hy
        by_contra! long
        rcases hub x (sub (inc hx)) y (sub (inc hy)) long with t | t
        · exact absent (t ▸ hx)
        · exact absent (t ▸ hy)
      by_cases small : ∃ x ∈ S, (neighbors S d x).card ≤ 1
      · obtain ⟨x,hx,deg⟩ := small
        have step := Erdos132.SecondDistanceCore.erase_arcs_le R symm S x
        rw [eql] at step
        have diff := card_erase_add_one hx
        have prior := ih (S.erase x).card (by omega) (S.erase x)
          (fun _ hz => sub (mem_of_mem_erase hz)) rfl
        omega
      · have minDeg (x : Plane) (hx : x ∈ S) : 2 ≤ (neighbors S d x).card := by
          by_contra! low
          exact small ⟨x,hx,by omega⟩
        by_cases ha : a ∈ S
        · have localStar : LongerStar S d a :=
            fun x hx y hy long => hub x (sub hx) y (sub hy) long
          have deg := star_degree hd localStar minDeg
          have step := Erdos132.SecondDistanceCore.erase_arcs_le R symm S a
          rw [eql] at step
          have cap := diameter_arcs hd (capOn (S.erase a) (erase_subset a S) (notMem_erase a S))
          change (Erdos132.SecondDistanceCore.arcs R (S.erase a)).card ≤ 2*(S.erase a).card at cap
          have diff := card_erase_add_one ha
          omega
        · have cap := diameter_arcs hd (capOn S (fun _ h => h) ha)
          change (Erdos132.SecondDistanceCore.arcs R S).card ≤ 2*S.card at cap
          omega
  have h := bound A.card A (fun _ h => h) rfl
  change (A.offDiag.filter (fun p => dist p.1 p.2=d)).card ≤ 2*(A.card+1) at h
  change (A.offDiag.filter (fun p => dist p.1 p.2=d)).card / 2 ≤ A.card+1
  omega

theorem support_le_add_one_of_longer_star {A T : Finset Plane} {a : Plane} {d : ℝ}
    (hd : 0 < d) (hub : LongerStar A d a) (sub : T ⊆ A) (supp : Supports A T d) :
    pairMultiplicity A d ≤ T.card+1 :=
  (support_multiplicity_le supp).trans (multiplicity_le_card_add_one_of_longer_star hd
    (show LongerStar T d a from fun x hx y hy long => hub x (sub hx) y (sub hy) long))

/-- If the diameter edges share a site, a counterexample at n ≥ 5 has no
site remaining after the first two convex peels. -/
theorem no_deep_of_diameter_star {A : Finset Plane} (size : 5 ≤ A.card)
    (few : (rareDistances A).card ≤ 1)
    (star : ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), (upper A d).card=1 →
      ∃ a, LongerStar A d a) : deep A = ∅ := by
  obtain ⟨d,realized,rank,popular,_⟩ := critical_second_of_few_rare A size few
  obtain ⟨a,hub⟩ := star d realized rank
  have bound := support_le_add_one_of_longer_star (A:=A) (T:=surface A) (dist_pos_of_mem_image realized) hub
    sdiff_subset (surface_support rank.le)
  have part : (surface A).card + (deep A).card = A.card :=
    card_sdiff_add_card_eq_card (peel_iter_subset A 2)
  exact card_eq_zero.mp (by omega)

end Erdos132.ExtremeLayerSupport
#print axioms Erdos132.ExtremeLayerSupport.shielded_nonleaf_neighbors
#print axioms Erdos132.ExtremeLayerSupport.multiplicity_le_card_add_one_of_longer_star
#print axioms Erdos132.ExtremeLayerSupport.support_le_add_one_of_longer_star
#print axioms Erdos132.ExtremeLayerSupport.no_deep_of_diameter_star
