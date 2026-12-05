/- Append to the checked second-distance plane geometry, and import WeightedNeighbors. -/
namespace Erdos132.ExtremeLayerSupport

open Finset Erdos132.RankOneInner
open Erdos132.RankOneMiddle (det)
open Erdos132.OuterFanCharge (TopTwo)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

noncomputable def extremeSites (A : Finset Plane) : Finset Plane :=
  A.filter (fun x => ¬ Inner A x)

/-- The middle of five designated blue neighbors of an extreme site must
be a leaf, when every longer distance equals D. No degree assumptions on
the sites outside the designation are used. -/
theorem five_subset_has_leaf {S T : Finset Plane} {u : Plane} {d D : ℝ}
    (top : TopTwo S d D) (hu : u ∈ S) (outer : ¬ Inner S u)
    (sub : T ⊆ neighbors S d u) (five : 5 ≤ T.card) :
    ∃ b ∈ T, neighbors S d b = {u} := by
  classical
  let Z := insert u T
  have subS : Z ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with eq | xt
    · simpa only [eq] using hu
    · exact (mem_filter.mp (sub xt)).1
  have outerZ : ¬ Inner Z u := by
    intro inside
    apply outer
    apply convexHull_mono ?_ inside
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne,subS mem⟩
  have inc : T ⊆ neighbors Z d u := by
    intro x xt
    exact mem_filter.mpr ⟨mem_insert_of_mem xt,(mem_filter.mp (sub xt)).2⟩
  have large : 5 ≤ (neighbors Z d u).card := five.trans (card_le_card inc)
  obtain ⟨v,inj,mem,distv,order⟩ := Erdos132.FanOrder.select top.positive outerZ
    (by decide : 0 < 5) large
  have back (i j : Fin 5) (h : i < j) : det u (v j) (v i) < 0 := by
    have rev : det u (v j) (v i) = -det u (v i) (v j) := by simp only [det]; ring
    rw [rev]
    exact neg_neg_of_pos (order i j h)
  have designated (i : Fin 5) : v i ∈ T := by
    rcases mem_insert.mp (mem i) with eq | it
    · have bad := distv i
      rw [eq,dist_self] at bad
      exact ((ne_of_gt top.positive) bad.symm).elim
    · exact it
  have leaf := Erdos132.OuterFanCharge.five_middle_leaf top hu
    (subS (mem 0)) (subS (mem 1)) (subS (mem 3)) (subS (mem 4)) outer
    (inj.ne (by decide : (0 : Fin 5) ≠ 1)) (inj.ne (by decide : (3 : Fin 5) ≠ 4))
    (distv 2) (distv 0) (distv 1) (distv 3) (distv 4)
    (back 0 2 (by decide)) (back 1 2 (by decide))
    (order 2 3 (by decide)) (order 2 4 (by decide))
  exact ⟨v 2,designated 2,leaf⟩

theorem outer_nonleaf_degree {S : Finset Plane} {u : Plane} {d D : ℝ}
    (top : TopTwo S d D) (hu : u ∈ S) (outer : ¬ Inner S u) :
    ((neighbors S d u).filter (fun y => neighbors S d y ≠ {u})).card ≤ 4 := by
  classical
  let T := (neighbors S d u).filter (fun y => neighbors S d y ≠ {u})
  change T.card ≤ 4
  by_contra! large
  have sub : T ⊆ neighbors S d u := filter_subset _ _
  obtain ⟨b,bt,leaf⟩ := five_subset_has_leaf top hu outer sub (by omega)
  exact (mem_filter.mp bt).2 leaf

private theorem degree_two_sub {S : Finset Plane} (d : ℝ) (x : Plane) :
    (neighbors S d x).filter (fun y => 2 ≤ (neighbors S d y).card) ⊆
      (neighbors S d x).filter (fun y => neighbors S d y ≠ {x}) := by
  intro y hy
  obtain ⟨adj,deg⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨adj,?_⟩
  intro eq
  rw [eq,card_singleton] at deg
  omega

/-- Set T supports the d-edges of S whenever it contains their endpoints. -/
def Supports (S T : Finset Plane) (d : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y = d → x ∈ T ∧ y ∈ T

private theorem top_two_count {S T : Finset Plane} {d D : ℝ}
    (top : TopTwo S d D) (rk : (upper S d).card ≤ 1)
    (sub : T ⊆ S) (supp : Supports S T d) :
    pairMultiplicity S d ≤ T.card +
      ((T.filter (fun x => 2 ≤ (neighbors S d x).card)) ∩ extremeSites S).card := by
  classical
  let O := extremeSites S
  let N := neighbors S d
  let E := S.offDiag.filter (fun p => dist p.1 p.2 = d)
  have suppE : ∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ T ∧ e.2 ∈ N e.1 := by
    rintro ⟨x,y⟩ he
    obtain ⟨off,dy⟩ := mem_filter.mp he
    obtain ⟨xs,ys,_⟩ := mem_offDiag.mp off
    obtain ⟨xt,yt⟩ := supp x xs y ys dy
    exact ⟨xt,yt,mem_filter.mpr ⟨ys,(dist_comm y x).trans dy⟩⟩
  have sym : ∀ x ∈ T, ∀ y ∈ T, y ∈ N x → x ∈ N y := by
    intro x xt y _ adj
    exact mem_filter.mpr ⟨sub xt,(dist_comm x y).trans (mem_filter.mp adj).2⟩
  have two : ∀ x ∈ T, x ∉ O → ((N x).filter (fun y => 2 ≤ (N y).card)).card ≤ 2 := by
    intro x xt no
    have inside : Inner S x := by
      by_contra outside
      exact no (mem_filter.mpr ⟨sub xt,outside⟩)
    let C := (N x).filter (fun y => 2 ≤ (N y).card)
    change C.card ≤ 2
    by_contra! large
    have subC : C ⊆ neighbors S d x := filter_subset _ _
    obtain ⟨y,hy,leaf⟩ := Erdos132.InnerBoundaryLeaf.subset_has_leaf
      top.positive rk (sub xt) inside subC (by omega)
    have degree : 2 ≤ (neighbors S d y).card := (mem_filter.mp hy).2
    rw [leaf,card_singleton] at degree
    omega
  have four : ∀ x ∈ T, x ∈ O → ((N x).filter (fun y => 2 ≤ (N y).card)).card ≤ 4 := by
    intro x xt out
    exact (card_le_card (degree_two_sub d x)).trans
      (outer_nonleaf_degree top (sub xt) (mem_filter.mp out).2)
  change E.card / 2 ≤ T.card + ((T.filter (fun x => 2 ≤ (N x).card)) ∩ O).card
  apply Nat.div_le_of_le_mul
  refine (Erdos132.WeightedNeighbors.card_arcs T O N E suppE sym two four).trans ?_
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  intro x hx
  simpa only [Finset.mem_inter] using hx

private theorem support_multiplicity_le {S T : Finset Plane} {d : ℝ}
    (supp : Supports S T d) : pairMultiplicity S d ≤ pairMultiplicity T d := by
  classical
  have inc : S.offDiag.filter (fun p => dist p.1 p.2=d) ⊆
      T.offDiag.filter (fun p => dist p.1 p.2=d) := by
    rintro ⟨x,y⟩ he
    obtain ⟨off,eq⟩ := mem_filter.mp he
    obtain ⟨xs,ys,ne⟩ := mem_offDiag.mp off
    obtain ⟨xt,yt⟩ := supp x xs y ys eq
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨xt,yt,ne⟩,eq⟩
  exact Nat.div_le_div_right (card_le_card inc)

/-- The rank-zero or rank-one multiplicity is bounded by the size of any
edge support, plus the number of its extreme sites with degree at least two.
Extremity and degrees are those of the original configuration S. -/
theorem multiplicity_support_extreme {S T : Finset Plane} {d : ℝ}
    (hd : 0 < d) (rk : (upper S d).card ≤ 1) (sub : T ⊆ S) (supp : Supports S T d) :
    pairMultiplicity S d ≤ T.card +
      ((T.filter (fun x => 2 ≤ (neighbors S d x).card)) ∩ extremeSites S).card := by
  classical
  rcases (upper S d).eq_empty_or_nonempty with empty | nonempty
  · have emptyT : upper T d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨image,gt⟩ := mem_filter.mp hr
      obtain ⟨⟨x,y⟩,off,eq⟩ := mem_image.mp image
      obtain ⟨xt,yt,_⟩ := mem_offDiag.mp off
      change dist x y = r at eq
      have p := realized_upper (sub xt) (sub yt) (gt.trans_eq eq.symm) hd
      simp [empty] at p
    have rankT : (upper T d).card ≤ 0 := by simp [emptyT]
    have dia := OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank T hd rankT
    have small : pairMultiplicity T d ≤ T.card := by simpa using dia
    have h0 := (support_multiplicity_le supp).trans small
    omega
  · obtain ⟨D,hD⟩ := nonempty
    have strict : d < D := (mem_filter.mp hD).2
    have larger (x : Plane) (xs : x ∈ S) (y : Plane) (ys : y ∈ S) (h : d < dist x y) :
        dist x y = D := card_le_one.mp rk _ (realized_upper xs ys h hd) _ hD
    have diameter (x : Plane) (xs : x ∈ S) (y : Plane) (ys : y ∈ S) : dist x y ≤ D := by
      by_cases h : d < dist x y
      · exact (larger x xs y ys h).le
      · exact (le_of_not_gt h).trans strict.le
    exact top_two_count ⟨hd,strict,diameter,larger⟩ rk sub supp

theorem multiplicity_le_card_add_extreme (S : Finset Plane) {d : ℝ}
    (hd : 0 < d) (rk : (upper S d).card ≤ 1) :
    pairMultiplicity S d ≤ S.card + (extremeSites S).card := by
  have h := multiplicity_support_extreme (S:=S) (T:=S) hd rk (fun _ h => h)
    (fun _ hx _ hy _ => ⟨hx,hy⟩)
  exact h.trans (Nat.add_le_add_left (card_le_card (fun _ hz => (mem_inter.mp hz).2)) _)

end Erdos132.ExtremeLayerSupport
#print axioms Erdos132.ExtremeLayerSupport.outer_nonleaf_degree
#print axioms Erdos132.ExtremeLayerSupport.multiplicity_support_extreme
#print axioms Erdos132.ExtremeLayerSupport.multiplicity_le_card_add_extreme
