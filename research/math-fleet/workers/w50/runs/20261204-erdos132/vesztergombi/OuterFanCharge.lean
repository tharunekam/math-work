import RankOneLens
import DiametralFlanks

namespace Erdos132.OuterFanCharge
open Erdos132.RankOneInner (Plane Inner neighbors)
open Erdos132.RankOneMiddle (det)
open scoped Classical

structure TopTwo (S : Finset Plane) (d D : ℝ) : Prop where
  positive : 0 < d
  strict : d < D
  diameter : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D
  larger : ∀ p ∈ S, ∀ q ∈ S, d < dist p q → dist p q = D

/-- Two blue neighbors of u that are red to w must flank the common blue
neighbor b. A shorter uw would put the extreme site u in their triangle. -/
theorem split_red {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    {u b w x y : Plane} (hu : u ∈ S) (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (extreme : ¬Inner S u) (hxy : x ≠ y)
    (hub : dist b u = d) (hwb : dist w b = d)
    (hux : dist x u = d) (huy : dist y u = d) (hwx : dist w x = D) (hwy : dist w y = D) :
    det u b x * det u b y < 0 := by
  by_cases h : d < dist u w
  · exact Erdos132.DiametralFlanks.separate top.positive top.strict (top.larger _ hu _ hw h)
      ((dist_comm u b).trans hub) hwb ((dist_comm u x).trans hux)
      ((dist_comm u y).trans huy) hwx hwy hxy
  · have one := Erdos132.RankOneLens.common_neighbors_le_one S hw extreme
      top.positive top.strict (le_of_not_gt h) top.diameter
    exact False.elim (hxy (Finset.card_le_one.mp one _
      (Finset.mem_filter.mpr ⟨hx, (dist_comm u x).trans hux, hwx⟩) _
      (Finset.mem_filter.mpr ⟨hy, (dist_comm u y).trans huy, hwy⟩)))

private theorem some_red {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    {u b w a x : Plane} (hw : w ∈ S) (ha : a ∈ S) (hx : x ∈ S)
    (wne : w ≠ u) (hwb : dist w b = d) (hbu : dist b u = d)
    (hau : dist a u = d) (hxu : dist x u = d) (sign : det u b a * det u b x < 0) :
    dist w a = D ∨ dist w x = D := by
  rcases mul_neg_iff.mp sign with ⟨pos, neg⟩ | ⟨neg, pos⟩
  · rcases OMA.R_erdos_132_R2.three_neighbor_gt top.positive hxu hbu hau hwb wne neg pos with l | r
    · exact Or.inr (top.larger _ hw _ hx l)
    · exact Or.inl (top.larger _ hw _ ha r)
  · rcases OMA.R_erdos_132_R2.three_neighbor_gt top.positive hau hbu hxu hwb wne neg pos with l | r
    · exact Or.inl (top.larger _ hw _ ha l)
    · exact Or.inr (top.larger _ hw _ hx r)

/-- If two flanks are on the other side from a, every second blue neighbor of b is red to a. -/
theorem red_at_single_flank {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    {u b w a x y : Plane} (hu : u ∈ S) (hw : w ∈ S) (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (extreme : ¬Inner S u) (wne : w ≠ u) (hxy : x ≠ y)
    (hwb : dist w b = d) (hbu : dist b u = d)
    (hau : dist a u = d) (hxu : dist x u = d) (hyu : dist y u = d)
    (ax : det u b a * det u b x < 0) (ay : det u b a * det u b y < 0)
    (side : 0 ≤ det u b x * det u b y) : dist w a = D := by
  by_contra nr
  have rx := (some_red top hw ha hx wne hwb hbu hau hxu ax).resolve_left nr
  have ry := (some_red top hw ha hy wne hwb hbu hau hyu ay).resolve_left nr
  exact (not_lt_of_ge side) (split_red top hu hw hx hy extreme hxy hbu hwb hxu hyu rx ry)

/-- For a four-neighbor fan, the first middle point has degree at most two.
The inner-site statement and the bound on its chord with the first pin are explicit inputs. -/
theorem four_middle_degree {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    {u b a x y : Plane} (hu : u ∈ S) (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (extreme : ¬Inner S u) (hxy : x ≠ y)
    (inner : Inner S b → (neighbors S d b).card ≤ 2) (short : dist b a ≤ d)
    (hbu : dist b u = d) (hau : dist a u = d) (hxu : dist x u = d) (hyu : dist y u = d)
    (ax : det u b a * det u b x < 0) (ay : det u b a * det u b y < 0)
    (side : 0 ≤ det u b x * det u b y) : (neighbors S d b).card ≤ 2 := by
  classical
  by_cases ib : Inner S b
  · exact inner ib
  let F := S.filter (fun w => dist b w = d ∧ dist a w = D)
  have small : F.card ≤ 1 := Erdos132.RankOneLens.common_neighbors_le_one S ha ib
    top.positive top.strict short top.diameter
  have sub : neighbors S d b ⊆ insert u F := by
    intro w hw
    obtain ⟨hwS, hwb⟩ := Finset.mem_filter.mp hw
    by_cases eqn : w = u
    · exact Finset.mem_insert.mpr (Or.inl eqn)
    · have ra := red_at_single_flank top hu hwS ha hx hy extreme eqn hxy hwb hbu
          hau hxu hyu ax ay side
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hwS, (dist_comm b w).trans hwb, (dist_comm a w).trans ra⟩))
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_insert_le u F
  omega

/-- Five blue rays with two flanks on each side exhibit a blue leaf, including
when the middle site is inner. Only the defining vertex must be extreme. -/
theorem five_middle_leaf {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    {u b a c x y : Plane} (hu : u ∈ S) (ha : a ∈ S) (hc : c ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (extreme : ¬Inner S u) (hac : a ≠ c) (hxy : x ≠ y)
    (hbu : dist b u = d) (hau : dist a u = d) (hcu : dist c u = d)
    (hxu : dist x u = d) (hyu : dist y u = d)
    (la : det u b a < 0) (lc : det u b c < 0) (rx : 0 < det u b x) (ry : 0 < det u b y) :
    neighbors S d b = {u} := by
  classical
  ext w
  constructor
  · intro hw
    apply Finset.mem_singleton.mpr
    by_contra ne
    obtain ⟨hwS, hwb⟩ := Finset.mem_filter.mp hw
    have same := mul_nonneg rx.le ry.le
    have ra := red_at_single_flank top hu hwS ha hx hy extreme ne hxy hwb hbu
      hau hxu hyu (mul_neg_of_neg_of_pos la rx) (mul_neg_of_neg_of_pos la ry) same
    have rc := red_at_single_flank top hu hwS hc hx hy extreme ne hxy hwb hbu
      hcu hxu hyu (mul_neg_of_neg_of_pos lc rx) (mul_neg_of_neg_of_pos lc ry) same
    have h := split_red top hu hwS ha hc extreme hac hbu hwb hau hcu ra rc
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos la.le lc.le)) h
  · intro hw
    have hwu : w = u := Finset.mem_singleton.mp hw
    rw [hwu]
    exact Finset.mem_filter.mpr ⟨hu, (dist_comm u b).trans hbu⟩

#print axioms Erdos132.OuterFanCharge.four_middle_degree
#print axioms Erdos132.OuterFanCharge.five_middle_leaf
end Erdos132.OuterFanCharge
