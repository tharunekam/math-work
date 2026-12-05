import OMAReductions.R_erdos_132_R2_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- SecondDistanceCore
section
namespace Erdos132.SecondDistanceCore

variable {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

def arcs (S : Finset α) : Finset (α × α) := S.offDiag.filter fun p => R p.1 p.2

def neighbors (S : Finset α) (v : α) : Finset α := S.filter (R v)

theorem erase_arcs_le (symm : ∀ x y, R x y → R y x) (S : Finset α) (v : α) :
    (arcs R S).card ≤ (arcs R (S.erase v)).card + 2 * (neighbors R S v).card := by
  let N := neighbors R S v
  let L := N.image (fun y => (v, y))
  let M := N.image (fun x => (x, v))
  have sub : arcs R S ⊆ arcs R (S.erase v) ∪ (L ∪ M) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hpair, hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hpair
    by_cases hxv : x = v
    · subst x
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, rfl⟩))
    by_cases hyv : y = v
    · subst y
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, symm _ _ hxy⟩, rfl⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, Finset.mem_erase.mpr ⟨hyv, hy⟩, hne⟩, hxy⟩)
  have hL : L.card ≤ (neighbors R S v).card := Finset.card_image_le
  have hM : M.card ≤ (neighbors R S v).card := Finset.card_image_le
  have h₁ := Finset.card_le_card sub
  have h₂ := Finset.card_union_le (arcs R (S.erase v)) (L ∪ M)
  have h₃ := Finset.card_union_le L M
  omega

theorem neighbor_erase (S : Finset α) {u v : α} (hv : v ∈ S) (h : R u v) :
    (neighbors R (S.erase v) u).card + 1 = (neighbors R S u).card := by
  have eqn : neighbors R (S.erase v) u = (neighbors R S u).erase v := by
    ext x
    simp only [neighbors, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [eqn]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hv, h⟩)

/- It suffices to treat induced subgraphs of minimum degree two in which degree-two
vertices form an independent set. The second deletion saves the shared edge. -/
theorem bound_of_core (symm : ∀ x y, R x y → R y x) (S : Finset α)
    (core : ∀ T ⊆ S, (∀ v ∈ T, 2 ≤ (neighbors R T v).card) →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v →
        (neighbors R T u).card = 2 → (neighbors R T v).card ≠ 2) →
      (arcs R T).card ≤ 3 * T.card) :
    (arcs R S).card ≤ 3 * S.card := by
  classical
  have bounded (n : ℕ) : ∀ T ⊆ S, T.card = n → (arcs R T).card ≤ 3 * T.card := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS hcard
      by_cases hd : ∀ v ∈ T, 2 ≤ (neighbors R T v).card
      · by_cases hi : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → R u v →
            (neighbors R T u).card = 2 → (neighbors R T v).card ≠ 2
        · exact core T hTS hd hi
        push Not at hi
        obtain ⟨u, hu, v, hv, huv, huvR, hdu, hdv⟩ := hi
        have hve : v ∈ T.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
        have huCard := Finset.card_erase_add_one hu
        have hvCard := Finset.card_erase_add_one hve
        have step₁ := erase_arcs_le R symm T u
        have step₂ := erase_arcs_le R symm (T.erase u) v
        have hnv := neighbor_erase R T hu (symm _ _ huvR)
        have small := ih ((T.erase u).erase v).card (by omega) ((T.erase u).erase v)
          (fun x hx => hTS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
        omega
      · push Not at hd
        obtain ⟨v, hv, hdeg⟩ := hd
        have step := erase_arcs_le R symm T v
        have size := Finset.card_erase_add_one hv
        have small := ih (T.erase v).card (by omega) (T.erase v)
          (fun _ hx => hTS (Finset.mem_of_mem_erase hx)) rfl
        omega
  exact bounded S.card S (fun _ h => h) rfl

end Erdos132.SecondDistanceCore
end

-- SecondDistanceReduction
section
namespace Erdos132.SecondDistanceCore
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R2 (offDiag_dist_card_le_of_upper_rank)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def larger (S : Finset Plane) (d : ℝ) : Finset ℝ :=
  (S.offDiag.image (fun p => dist p.1 p.2)).filter (d < ·)

theorem larger_mono {T S : Finset Plane} (h : T ⊆ S) (d : ℝ) :
    larger T d ⊆ larger S d := by
  intro r hr
  obtain ⟨him, gt⟩ := Finset.mem_filter.mp hr
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨hx, hy, ne⟩ := Finset.mem_offDiag.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨h hx, h hy, ne⟩, rfl⟩, gt⟩

theorem arcs_le_of_degree_le_three (S : Finset Plane) (d : ℝ)
    (deg : ∀ v ∈ S, (neighbors (fun x y => dist x y = d) S v).card ≤ 3) :
    (arcs (fun x y => dist x y = d) S).card ≤ 3 * S.card := by
  classical
  let E := arcs (fun x y => dist x y = d) S
  have eqn : E.filter (fun p => p.1 ∈ S) = E := by
    ext ⟨x,y⟩
    simp [E, arcs, Finset.mem_offDiag, and_assoc, and_left_comm, and_comm]
  have fiber (v : Plane) : (E.filter (fun p => p.1 = v)).card ≤
      (neighbors (fun x y => dist x y = d) S v).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨x,y⟩ hp
      obtain ⟨hE, hxv⟩ := Finset.mem_filter.mp hp
      change x = v at hxv
      subst x
      obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp hE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_offDiag.mp hxy).2.1, hd⟩
    · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
      have h₁ : x = v := (Finset.mem_filter.mp hx).2
      have h₂ : z = v := (Finset.mem_filter.mp hz).2
      exact Prod.ext (h₁.trans h₂.symm) he
  calc E.card = (E.filter (fun p => p.1 ∈ S)).card := by rw [eqn]
    _ = ∑ v ∈ S, (E.filter (fun p => p.1 = v)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter (s := E) (t := S) (g := Prod.fst)).symm
    _ ≤ ∑ _v ∈ S, 3 := Finset.sum_le_sum fun v hv => (fiber v).trans (deg v hv)
    _ = 3 * S.card := by simp [Nat.mul_comm]

/- The geometric input only has to treat true second distances in induced graphs
with minimum degree two, independent degree-two vertices and a vertex of degree four or more. -/
theorem second_distance_of_core
    (geometric : ∀ (T : Finset Plane) (d : ℝ), 0 < d → (larger T d).card = 1 →
      (∀ v ∈ T, 2 ≤ (neighbors (fun x y => dist x y = d) T v).card) →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → dist u v = d →
        (neighbors (fun x y => dist x y = d) T u).card = 2 →
        (neighbors (fun x y => dist x y = d) T v).card ≠ 2) →
      (∃ v ∈ T, 4 ≤ (neighbors (fun x y => dist x y = d) T v).card) →
      (arcs (fun x y => dist x y = d) T).card ≤ 3 * T.card) :
    OMA.R_erdos_132_R2_H1_R1.H1 := by
  classical
  intro S d hd hrank
  let R := fun (x y : Plane) => dist x y = d
  have symm : ∀ x y, R x y → R y x := fun x y h => (dist_comm y x).trans h
  have total := bound_of_core R symm S (by
    intro T sub low independent
    have upper : (larger T d).card ≤ 1 := (Finset.card_le_card (larger_mono sub d)).trans hrank
    by_cases hzero : (larger T d).card = 0
    · have h := offDiag_dist_card_le_of_upper_rank T.card T d 0 rfl hd (by exact hzero.le)
      change (T.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 3 * T.card
      omega
    by_cases high : ∃ v ∈ T, 4 ≤ (neighbors R T v).card
    · exact geometric T d hd (by omega) low independent high
    push Not at high
    exact arcs_le_of_degree_le_three T d fun v hv => Nat.le_of_lt_succ (high v hv))
  change 2 * ((S.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2) ≤ 3 * S.card
  change (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 3 * S.card at total
  omega

end Erdos132.SecondDistanceCore
end

-- DegreeFourCharge
section
namespace Erdos132.DegreeFourCharge

open Finset

/- Two distinct degree-two neighbors per degree-four vertex pay for the
excess above average degree three. The relation need only be symmetric on
the finite site set; loops and vertices of degrees zero or one are allowed. -/
theorem ordered_bound {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [DecidableRel R]
    (symm : ∀ x ∈ S, ∀ y ∈ S, R x y → R y x)
    (maximum : ∀ x ∈ S, (S.filter (R x)).card ≤ 4)
    (four : ∀ x ∈ S, (S.filter (R x)).card=4 →
      ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ R x y ∧ R x z ∧
        (S.filter (R y)).card=2 ∧ (S.filter (R z)).card=2) :
    (S.offDiag.filter (fun e => R e.1 e.2)).card ≤ 3*S.card := by
  classical
  let deg (x : α) := (S.filter (R x)).card
  let H := S.filter fun x => deg x=4
  let L := S.filter fun x => deg x=2
  have lower (x : α) (hx : x ∈ H) : 2 ≤ (L.filter (R x)).card := by
    obtain ⟨xs,xd⟩ := mem_filter.mp hx
    obtain ⟨y,hy,z,hz,yz,xy,xz,dy,dz⟩ := four x xs xd
    exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,dy⟩,xy⟩,
      z,mem_filter.mpr ⟨mem_filter.mpr ⟨hz,dz⟩,xz⟩,yz⟩
  have upper (y : α) (hy : y ∈ L) : (H.filter (fun x => R x y)).card ≤ 2 := by
    obtain ⟨ys,yd⟩ := mem_filter.mp hy
    change deg y=2 at yd
    rw [←yd]
    apply card_le_card
    intro x hx
    obtain ⟨hh,xy⟩ := mem_filter.mp hx
    have xs := (mem_filter.mp hh).1
    exact mem_filter.mpr ⟨xs,symm x xs y ys xy⟩
  have count : 2*H.card ≤ 2*L.card := calc
    _ = ∑ _ ∈ H, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ H, (L.filter (R x)).card := sum_le_sum lower
    _ = ∑ y ∈ L, (H.filter (fun x => R x y)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _ ∈ L, (2 : ℕ) := sum_le_sum upper
    _ = _ := by simp [Nat.mul_comm]
  have balance : H.card ≤ L.card := by omega
  have point (x : α) (hx : x ∈ S) :
      deg x+(if deg x=2 then 1 else 0) ≤ 3+(if deg x=4 then 1 else 0) := by
    have maxd : deg x ≤ 4 := maximum x hx
    split_ifs <;> omega
  have tally := sum_le_sum point
  have low : (∑ x ∈ S, (if deg x=2 then 1 else 0 : ℕ))=L.card := (card_filter _ _).symm
  have high : (∑ x ∈ S, (if deg x=4 then 1 else 0 : ℕ))=H.card := (card_filter _ _).symm
  have three : (∑ _ ∈ S, (3 : ℕ))=3*S.card := by simp [Nat.mul_comm]
  rw [sum_add_distrib,sum_add_distrib,low,high,three] at tally
  have sum_bound : (∑ x ∈ S, deg x) ≤ 3*S.card := by omega
  let E := S.offDiag.filter (fun e => R e.1 e.2)
  calc
    E.card = ∑ x ∈ S, (E.filter (fun e => e.1=x)).card :=
      card_eq_sum_card_fiberwise (f:=Prod.fst) (fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1)
    _ ≤ ∑ x ∈ S, deg x := by
      apply sum_le_sum
      intro x _
      apply card_le_card_of_injOn Prod.snd
      · intro e he
        obtain ⟨edge,first⟩ := mem_filter.mp he
        obtain ⟨base,rel⟩ := mem_filter.mp edge
        exact mem_filter.mpr ⟨(mem_offDiag.mp base).2.1,first ▸ rel⟩
      · intro e he f hf eq
        exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq
    _ ≤ _ := sum_bound

end Erdos132.DegreeFourCharge
end

-- RankOneInner
section
/- Append to the canonical statement and R2 reduction, or import OMAReductions.R_erdos_132_R2.
   Research support for OMA.R_erdos_132_R2_H1_R1.H1, not a complete proof. -/
namespace Erdos132.RankOneInner
open scoped Classical
open OMA.R_erdos_132_R2 (exists_dist_gt_of_mem_convexHull_erase
  exists_sandwich_of_three_on_circle three_neighbor_gt)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def upper (S : Finset Plane) (d : ℝ) : Finset ℝ :=
  (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r)
def Inner (S : Finset Plane) (x : Plane) : Prop :=
  x ∈ convexHull ℝ ((S.erase x : Finset Plane) : Set Plane)

lemma realized_upper {S : Finset Plane} {d : ℝ} {x y : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (h : d < dist x y) (hd : 0 < d) :
    dist x y ∈ upper S d := by
  have hne : x ≠ y := dist_pos.mp (lt_trans hd h)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩, rfl⟩, h⟩

/- Any non-extreme site is incident only to distances at most d. -/
theorem inner_dist_le {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) {x y : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (hi : Inner S x) :
    dist x y ≤ d := by
  by_contra! h
  obtain ⟨z, hz, hgt⟩ := exists_dist_gt_of_mem_convexHull_erase hi
  have ha := realized_upper hx hy h hd
  have hb := realized_upper (Finset.mem_of_mem_erase hz) hy (lt_trans h hgt) hd
  have hc : 1 < (upper S d).card :=
    Finset.one_lt_card.mpr ⟨_, ha, _, hb, ne_of_lt hgt⟩
  omega

/- Every rank-zero or rank-one edge has an extreme endpoint. -/
theorem edge_has_outer {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) {x y : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : dist x y = d) :
    ¬ Inner S x ∨ ¬ Inner S y := by
  by_cases hix : Inner S x
  · right
    intro hiy
    obtain ⟨z, hz, hgt⟩ := exists_dist_gt_of_mem_convexHull_erase hix
    have hle := inner_dist_le hd hrank hy (Finset.mem_of_mem_erase hz) hiy
    rw [dist_comm y z] at hle
    linarith
  · exact Or.inl hix

noncomputable def neighbors (S : Finset Plane) (d : ℝ) (v : Plane) : Finset Plane :=
  S.filter (fun w => dist w v = d)
noncomputable def innerNeighbors (S : Finset Plane) (d : ℝ) (v : Plane) : Finset Plane :=
  S.filter (fun w => dist w v = d ∧ Inner S w)

/- If the two flanking neighbors are inner, the middle neighbor is a leaf. -/
theorem sandwich_leaf {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) {v a₁ a₂ a₃ : Plane}
    (hv : v ∈ S) (h₁ : a₁ ∈ S) (h₂ : a₂ ∈ S) (h₃ : a₃ ∈ S)
    (hi₁ : Inner S a₁) (hi₃ : Inner S a₃)
    (hd₁ : dist a₁ v = d) (hd₂ : dist a₂ v = d) (hd₃ : dist a₃ v = d)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    neighbors S d a₂ = {v} := by
  ext w
  constructor
  · intro hw
    have hwf : w ∈ S ∧ dist w a₂ = d := Finset.mem_filter.mp hw
    apply Finset.mem_singleton.mpr
    by_contra hne
    rcases three_neighbor_gt hd hd₁ hd₂ hd₃ hwf.2 hne hdet₁ hdet₃ with h | h
    · have hle := inner_dist_le hd hrank h₁ hwf.1 hi₁
      rw [dist_comm a₁ w] at hle
      exact (not_lt_of_ge hle) h
    · have hle := inner_dist_le hd hrank h₃ hwf.1 hi₃
      rw [dist_comm a₃ w] at hle
      exact (not_lt_of_ge hle) h
  · intro hw
    have heq : w = v := Finset.mem_singleton.mp hw
    subst w
    exact Finset.mem_filter.mpr ⟨hv, (dist_comm v a₂).trans hd₂⟩

/- An excess of inner neighbors exhibits a deletable degree-one vertex. -/
theorem exists_leaf_of_three_inner {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) {v : Plane} (hv : v ∈ S)
    (hcard : 3 ≤ (innerNeighbors S d v).card) :
    ∃ a ∈ S, Inner S a ∧ neighbors S d a = {v} := by
  let T := innerNeighbors S d v
  have hT : ∀ a ∈ T, dist a v = d := fun a ha => (Finset.mem_filter.mp ha).2.1
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hdet₁, hdet₃⟩ :=
    exists_sandwich_of_three_on_circle hd T hcard hT
  have h₁ : a₁ ∈ S ∧ dist a₁ v = d ∧ Inner S a₁ := Finset.mem_filter.mp ha₁
  have h₂ : a₂ ∈ S ∧ dist a₂ v = d ∧ Inner S a₂ := Finset.mem_filter.mp ha₂
  have h₃ : a₃ ∈ S ∧ dist a₃ v = d ∧ Inner S a₃ := Finset.mem_filter.mp ha₃
  exact ⟨a₂, h₂.1, h₂.2.2, sandwich_leaf hd hrank hv h₁.1 h₂.1 h₃.1
    h₁.2.2 h₃.2.2 (hT a₁ ha₁) (hT a₂ ha₂) (hT a₃ ha₃) hdet₁ hdet₃⟩

theorem inner_degree_le_two {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1)
    (hmin : ∀ a ∈ S, 2 ≤ (neighbors S d a).card)
    {v : Plane} (hv : v ∈ S) :
    (innerNeighbors S d v).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, _, hleaf⟩ := exists_leaf_of_three_inner hd hrank hv (by omega)
  have hm := hmin a ha
  rw [hleaf, Finset.card_singleton] at hm
  omega

/- A second useful restriction: a middle neighbor cannot have two inner
    neighbors if the center is itself inner. No angular position of w is needed. -/
theorem middle_no_other_inner {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) {v a₁ a₂ a₃ w : Plane}
    (h₁ : a₁ ∈ S) (h₃ : a₃ ∈ S) (hw : w ∈ S) (hiw : Inner S w)
    (hd₁ : dist a₁ v = d) (hd₂ : dist a₂ v = d) (hd₃ : dist a₃ v = d)
    (hdw : dist w a₂ = d)
    (hdet₁ : (a₂.ofLp 0 - v.ofLp 0) * (a₁.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₁.ofLp 0 - v.ofLp 0) < 0)
    (hdet₃ : 0 < (a₂.ofLp 0 - v.ofLp 0) * (a₃.ofLp 1 - v.ofLp 1) -
      (a₂.ofLp 1 - v.ofLp 1) * (a₃.ofLp 0 - v.ofLp 0)) :
    w = v := by
  by_contra hne
  rcases three_neighbor_gt hd hd₁ hd₂ hd₃ hdw hne hdet₁ hdet₃ with h | h
  · exact (not_lt_of_ge (inner_dist_le hd hrank hw h₁ hiw)) h
  · exact (not_lt_of_ge (inner_dist_le hd hrank hw h₃ hiw)) h

end Erdos132.RankOneInner
end

-- RankOneMiddle
section
namespace Erdos132.RankOneMiddle
open Erdos132.RankOneInner
open scoped Classical

def det (u v w : Plane) : ℝ :=
  (v.ofLp 0 - u.ofLp 0) * (w.ofLp 1 - u.ofLp 1) -
  (v.ofLp 1 - u.ofLp 1) * (w.ofLp 0 - u.ofLp 0)

end Erdos132.RankOneMiddle
end

-- InnerArcAlgebra
section
namespace Erdos132.InnerArcAlgebra

/- A unit-circle chart in which the middle ray is horizontal. Equality
of the two projections at the negative flank forces the other projection
to be nonpositive, as soon as the two adjacent chords are short. -/
theorem other_nonpositive {K A S C T x y : ℝ}
    (k : 0<K) (a : K≤2*A) (c : K≤2*C) (s : 0<S) (t : 0≤T)
    (asq : S^2=K^2-A^2) (csq : T^2=K^2-C^2)
    (left : x≤0) (tie : A*x-S*y=K*x) : C*x+T*y≤0 := by
  have a0 : 0≤A := by linarith
  have c0 : 0≤C := by linarith
  have ak : A≤K := (sq_le_sq₀ a0 k.le).mp (by nlinarith [sq_nonneg S])
  have minc : K^2≤(2*C)^2 := (sq_le_sq₀ k.le (by linarith)).mpr c
  have two : 0≤2*C^2-K*(K-A) := by
    nlinarith only [minc,mul_nonneg k.le (show 0≤2*A-K by linarith)]
  have prod : 0≤K*(K-A)*(2*C^2-K*(K-A)) :=
    mul_nonneg (mul_nonneg k.le (sub_nonneg.mpr ak)) two
  have id : (C*S)^2-((K-A)*T)^2 = K*(K-A)*(2*C^2-K*(K-A)) := by
    simp only [mul_pow,asq,csq]
    ring
  have cmp : (K-A)*T≤C*S :=
    (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr ak) t) (mul_nonneg c0 s.le)).mp (by linarith)
  have h : S*(C*x+T*y)=x*(C*S-(K-A)*T) := by
    linear_combination -T*tie
  exact nonpos_of_mul_nonpos_right (h.trans_le
    (mul_nonpos_of_nonpos_of_nonneg left (sub_nonneg.mpr cmp))) s

end Erdos132.InnerArcAlgebra
end

-- InnerThreeOuter
section
/- Append after canonical R2, RankOneInner, and the separately imported InnerArcAlgebra. -/
namespace Erdos132.InnerThreeOuter

open Finset Erdos132.RankOneInner
open OMA.R_erdos_132_R2 (dist_sq_coords card_circle_inter_le_two)
open scoped Classical

noncomputable def X (v b z : Plane) : ℝ :=
  (b 0-v 0)*(z 0-v 0)+(b 1-v 1)*(z 1-v 1)

noncomputable def Y (v b z : Plane) : ℝ :=
  (b 0-v 0)*(z 1-v 1)-(b 1-v 1)*(z 0-v 0)

private theorem chart_norm (v b z : Plane) :
    (X v b z)^2+(Y v b z)^2=(dist b v)^2*(dist z v)^2 := by
  simp only [X,Y,dist_sq_coords]
  ring

private theorem chart_inner (v b z u : Plane) :
    2*(X v b z*X v b u+Y v b z*Y v b u)=
      (dist b v)^2*((dist z v)^2+(dist u v)^2-(dist z u)^2) := by
  simp only [X,Y,dist_sq_coords]
  ring

private theorem chart_proj (v b u : Plane) :
    2*X v b u=(dist b v)^2+(dist u v)^2-(dist b u)^2 := by
  simp only [X,dist_sq_coords]
  ring

/- A finite hull point has a distinct site on the nonpositive side of
each through-point linear functional, including a supporting-boundary tie. -/
theorem support_nonpos {S : Finset Plane} {v : Plane} (inside : Inner S v) (b : Plane) :
    ∃ z ∈ S.erase v, X v b z≤0 := by
  classical
  let L (z : Plane) := (b 0-v 0)*z 0+(b 1-v 1)*z 1
  have linear : IsLinearMap ℝ L := by
    constructor
    · intro x y
      change _*((x 0)+(y 0))+_*((x 1)+(y 1))=L x+L y
      dsimp [L]
      ring
    · intro a x
      change _*(a*x 0)+_*(a*x 1)=a*L x
      dsimp [L]
      ring
  by_contra! allpos
  have sub : ((S.erase v : Finset Plane) : Set Plane) ⊆ {u | L v<L u} := by
    intro z hz
    have h := allpos z hz
    change L v<L z
    dsimp only [X] at h
    dsimp only [L]
    linarith only [h]
  have bad := convexHull_min sub (convex_halfSpace_gt linear (L v)) inside
  exact (lt_irrefl (L v)) bad

private theorem red_equal {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper S d).card≤1) {x a b : Plane}
    (hx : x∈S) (ha : a∈S) (hb : b∈S) (farA : d<dist x a) (farB : d<dist x b) :
    dist x a=dist x b :=
  (card_le_one.mp rank) _ (realized_upper hx ha farA hd) _ (realized_upper hx hb farB hd)

/- A site other than v is beyond the second-largest radius from at most
two boundary sites of the d-circle about v. -/
theorem far_boundary_le_two {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper S d).card≤1) (v z : Plane) (hz : z∈S) (ne : v≠z) :
    (S.filter (fun a => dist a v=d ∧ d<dist z a)).card≤2 := by
  classical
  let F := S.filter (fun a => dist a v=d ∧ d<dist z a)
  rcases F.eq_empty_or_nonempty with emp | yes
  · change F.card≤2
    simp [emp]
  obtain ⟨a,ha⟩ := yes
  obtain ⟨aS,_,farA⟩ := mem_filter.mp ha
  apply le_trans _ (card_circle_inter_le_two S v z ne d (dist z a))
  apply card_le_card
  intro t ht
  obtain ⟨tS,tv,farT⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨tS,tv,(dist_comm _ _).trans (red_equal hd rank hz tS aS farT farA)⟩

/- The two short flanks of a sandwich on the second-distance circle force
all three blue neighbors onto a second circle about a different site. -/
theorem short_sandwich_impossible {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper S d).card≤1) {v a b c : Plane} (inside : Inner S v)
    (aS : a∈S) (bS : b∈S) (cS : c∈S)
    (av : dist a v=d) (bv : dist b v=d) (cv : dist c v=d)
    (shortA : dist b a≤d) (shortC : dist b c≤d)
    (negA : Y v b a<0) (posC : 0<Y v b c) : False := by
  classical
  obtain ⟨z,hz,xleft⟩ := support_nonpos inside b
  obtain ⟨zv,zS⟩ := mem_erase.mp hz
  let K := d^2
  have k : 0<K := sq_pos_of_pos hd
  have xb : X v b b=K := by
    change X v b b=d^2
    rw [←bv,dist_sq_coords]
    unfold X
    ring
  have yb : Y v b b=0 := by unfold Y; ring
  have near (u : Plane) (uv : dist u v=d) (small : dist b u≤d) : K≤2*X v b u := by
    have h := chart_proj v b u
    rw [bv,uv] at h
    have sq := (sq_le_sq₀ dist_nonneg hd.le).mpr small
    dsimp only [K]
    linarith
  have ap := near a av shortA
  have cp := near c cv shortC
  have norm (u : Plane) (uv : dist u v=d) : (Y v b u)^2=K^2-(X v b u)^2 := by
    have h := chart_norm v b u
    rw [bv,uv] at h
    dsimp only [K]
    nlinarith only [h]
  have far (u : Plane) (uv : dist u v=d)
      (proj : X v b z*X v b u+Y v b z*Y v b u≤0) : d<dist z u := by
    have h := chart_inner v b z u
    rw [bv,uv] at h
    have zpos := sq_pos_of_pos (dist_pos.mpr zv)
    apply (sq_lt_sq₀ hd.le dist_nonneg).mp
    by_contra! no
    have prod := mul_pos (sq_pos_of_pos hd)
      (show 0<(dist z v)^2+d^2-(dist z u)^2 by linarith)
    linarith only [h,proj,prod]
  have fb : d<dist z b := far b bv (by
    rw [xb,yb,mul_zero,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg xleft k.le)
  have tie (u : Plane) (hu : u∈S) (uv : dist u v=d) (fu : d<dist z u) :
      X v b z*X v b u+Y v b z*Y v b u=K*X v b z := by
    have he := red_equal hd rank zS hu bS fu fb
    have h := chart_inner v b z u
    have g := chart_inner v b z b
    rw [uv,bv,he] at h
    rw [bv,xb,yb] at g
    linarith only [h,g]
  have both : d<dist z a ∧ d<dist z c := by
    by_cases up : 0≤Y v b z
    · have fa := far a av (add_nonpos (mul_nonpos_of_nonpos_of_nonneg xleft (by linarith only [ap,k]))
        (mul_nonpos_of_nonneg_of_nonpos up negA.le))
      have h := Erdos132.InnerArcAlgebra.other_nonpositive k ap cp (neg_pos.mpr negA)
        posC.le (by simpa using norm a av) (norm c cv) xleft
        (show X v b a*X v b z-(-Y v b a)*Y v b z=K*X v b z by linarith only [tie a aS av fa])
      exact ⟨fa,far c cv (by linarith only [h])⟩
    · have down : Y v b z≤0 := (lt_of_not_ge up).le
      have fc := far c cv (add_nonpos (mul_nonpos_of_nonpos_of_nonneg xleft (by linarith only [cp,k]))
        (mul_nonpos_of_nonpos_of_nonneg down posC.le))
      have h := Erdos132.InnerArcAlgebra.other_nonpositive k cp ap posC
        (neg_nonneg.mpr negA.le) (norm c cv) (by simpa using norm a av) xleft
        (show X v b c*X v b z-Y v b c*(-Y v b z)=K*X v b z by linarith only [tie c cS cv fc])
      exact ⟨far a av (by linarith only [h]),fc⟩
  let F := S.filter (fun u => dist u v=d ∧ d<dist z u)
  have inc : ({a,b,c} : Finset Plane) ⊆ F := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_filter.mpr ⟨aS,av,both.1⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_filter.mpr ⟨bS,bv,fb⟩
    have eq := mem_singleton.mp hu
    subst u
    exact mem_filter.mpr ⟨cS,cv,both.2⟩
  have ab : a≠b := fun h => lt_irrefl (0:ℝ) (by simpa only [h,yb] using negA)
  have ac : a≠c := fun h => (not_lt_of_ge posC.le) (h ▸ negA)
  have bc : b≠c := fun h => lt_irrefl (0:ℝ) (by simpa only [←h,yb] using posC)
  have count := (card_le_card inc).trans (far_boundary_le_two hd rank v z zS zv.symm)
  simpa [ab,ac,bc] using count

end Erdos132.InnerThreeOuter
end

-- InnerRedCap
section
namespace Erdos132.InnerRedCap

/- The unit circle has two pins (u,s) and (u,-s) at the red distance
from (1,0), with their mutual chord at most one. A second blue neighbor
(x,y) in the unit disk at red distance from (u,s) is forced to have
squared distance exactly two from the opposite pin. -/
theorem two_red_cap {u s x y : ℝ}
    (unit : u^2+s^2=1) (short : 4*s^2≤1) (red : u<1/2)
    (disk : x^2+y^2≤1) (blue : (x-1)^2+y^2=1)
    (far : (x-u)^2+(y-s)^2=2-2*u) :
    (x-u)^2+(y+s)^2=2 ∧ 2<2-2*u := by
  have neg : u<0 := by
    by_contra! h
    nlinarith only [mul_nonneg h (show 0≤1/2-u by linarith),unit,short,red]
  have proj : u*x+s*y≤u := by nlinarith only [unit,far,disk]
  have capid : (x-u^2)^2+(y-u*s)^2 =
      x^2+y^2-2*u*(u*x+s*y)+u^2 := by
    linear_combination u^2*unit
  have cap : (x-u^2)^2+(y-u*s)^2≤ s^2 := by
    nlinarith only [capid, disk, unit,
      mul_nonneg (show 0≤ -u by linarith) (sub_nonneg.mpr proj)]
  have pin : (1-u^2)^2+(u*s)^2=s^2 := by
    linear_combination (u^2-1)*unit
  have para : (x-1)^2+y^2+(x+1-2*u^2)^2+(y-2*u*s)^2 =
      2*((x-u^2)^2+(y-u*s)^2)+2*((1-u^2)^2+(u*s)^2) := by ring
  have sx := sq_nonneg (x+1-2*u^2)
  have sy := sq_nonneg (y-2*u*s)
  have s4 : s^2=1/4 := by linarith
  have u4 : u^2=3/4 := by linarith
  have m1 : (x+1-2*u^2)^2=0 := by linarith
  have m2 : (y-2*u*s)^2=0 := by linarith
  have xx : x=1/2 := by
    have z := (sq_eq_zero_iff.mp m1)
    linarith
  have yy : y=2*u*s := by
    have z := (sq_eq_zero_iff.mp m2)
    linarith
  constructor
  · rw [xx,yy]
    calc
      (1/2-u)^2+(2*u*s+s)^2 = (1/2-u)^2+s^2*(2*u+1)^2 := by ring
      _ = 2 := by rw [s4]; nlinarith only [u4]
  · linarith

/- A secondary blue neighbor of an equilateral outer pin determines a
single normalized longitudinal coordinate, strictly between 1/6 and 1/2.
The variable t is the signed transverse contribution to its farther chord. -/
theorem equilateral_location {x y t : ℝ}
    (rad : x^2+y^2=2*x) (disk : 2*x≤1)
    (far : 3*x+t=2) (transverse : t^2=3*y^2) :
    6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 := by
  have h : 6*x^2-9*x+2=0 := by
    linear_combination (3*rad+transverse+(2-3*x+t)*(-far))/2
  constructor
  · exact h
  constructor
  · nlinarith only [h,sq_nonneg x]
  · by_contra! hx
    have hx' : x=1/2 := by linarith
    rw [hx'] at h
    norm_num at h

theorem equilateral_unique {x z : ℝ} (hx : 6*x^2-9*x+2=0)
    (hz : 6*z^2-9*z+2=0) (a : x≤1/2) (b : z≤1/2) : x=z := by
  have eq : (x-z)*(6*(x+z)-9)=0 := by linear_combination hx-hz
  rcases mul_eq_zero.mp eq with h|h
  · linarith
  · linarith

end Erdos132.InnerRedCap
end

-- InnerTwoRed
section
/- Append after the canonical R2 reduction, RankOneInner, and InnerThreeOuter.
   Import InnerRedCap separately. -/
namespace Erdos132.InnerTwoRed

open Finset Erdos132.RankOneInner Erdos132.InnerThreeOuter
open OMA.R_erdos_132_R2 (dist_sq_coords)
open scoped Classical

noncomputable def P (v b z : Plane) (d : ℝ) := X v b z/d^2
noncomputable def Q (v b z : Plane) (d : ℝ) := Y v b z/d^2
noncomputable def R (d : ℝ) (z t : Plane) := (dist z t/d)^2

theorem chart {v b : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) (z t : Plane) :
    (P v b z d-P v b t d)^2+(Q v b z d-Q v b t d)^2=R d z t := by
  have raw : (X v b z-X v b t)^2+(Y v b z-Y v b t)^2=
      (dist b v)^2*(dist z t)^2 := by
    simp only [X,Y,dist_sq_coords]
    ring
  unfold P Q R
  rw [←sub_div,←sub_div,div_pow,div_pow,←add_div,raw,bv,div_pow]
  field_simp
  <;> ring

theorem chart_origin (v b : Plane) (d : ℝ) : P v b v d=0 ∧ Q v b v d=0 := by
  simp [P,Q,X,Y]

theorem chart_pin {v b : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) :
    P v b b d=1 ∧ Q v b b d=0 := by
  have h : X v b b=(dist b v)^2 := by rw [dist_sq_coords]; unfold X; ring
  have k : Y v b b=0 := by unfold Y; ring
  simp [P,Q,h,k,bv,hd.ne']

theorem radius {v b z : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) :
    (P v b z d)^2+(Q v b z d)^2=R d z v := by
  simpa only [(chart_origin v b d).1,(chart_origin v b d).2,sub_zero] using chart hd bv z v

theorem from_pin {v b z : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) :
    (P v b z d-1)^2+(Q v b z d)^2=R d z b := by
  simpa only [(chart_pin hd bv).1,(chart_pin hd bv).2,sub_zero] using chart hd bv z b

theorem R_one {d : ℝ} (hd : 0<d) {z t : Plane} (eq : dist z t=d) : R d z t=1 := by
  simp [R,eq,hd.ne']

theorem R_gt {d : ℝ} (hd : 0<d) (z t : Plane) : 1<R d z t ↔ d<dist z t := by
  have h := sq_lt_sq₀ (a:=(1:ℝ)) (b:=dist z t/d) (by norm_num) (div_nonneg dist_nonneg hd.le)
  simpa [R,lt_div_iff₀ hd] using h

theorem R_le {d : ℝ} (hd : 0<d) {z t : Plane} (le : dist z t≤d) : R d z t≤1 :=
  le_of_not_gt (fun h => (not_lt_of_ge le) ((R_gt hd z t).mp h))

theorem R_pos {d : ℝ} (hd : 0<d) {z t : Plane} (ne : z≠t) : 0<R d z t :=
  sq_pos_of_pos (div_pos (dist_pos.mpr ne) hd)

theorem R_red_eq {S : Finset Plane} {d : ℝ} (hd : 0<d) (rk : (upper S d).card≤1)
    {a b z t : Plane} (aS : a∈S) (bS : b∈S) (zS : z∈S) (tS : t∈S)
    (ab : 1<R d a b) (zt : 1<R d z t) : R d a b=R d z t := by
  have eq := card_le_one.mp rk _ (realized_upper aS bS ((R_gt hd a b).mp ab) hd)
    _ (realized_upper zS tS ((R_gt hd z t).mp zt) hd)
  simp only [R,eq]

/- In the unit pin chart, two distinct equidistant flanks are conjugates. -/
theorem reflect {v b a c : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d)
    (av : dist a v=d) (cv : dist c v=d) (ac : a≠c)
    (same : R d a b=R d c b) :
    P v b c d=P v b a d ∧ Q v b c d= -Q v b a d := by
  have ua := (radius (z:=a) hd bv).trans (R_one hd av)
  have uc := (radius (z:=c) hd bv).trans (R_one hd cv)
  have ab := from_pin (z:=a) hd bv
  have cb := from_pin (z:=c) hd bv
  have ex : P v b c d=P v b a d := by nlinarith only [ua,uc,ab,cb,same]
  refine ⟨ex,?_⟩
  rw [ex] at uc
  have eq : (Q v b c d)^2=(Q v b a d)^2 := by linarith only [ua,uc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with yy | yy
  · have h := chart hd bv a c
    rw [ex,yy] at h
    have pos := R_pos hd ac
    simp at h
    linarith
  · exact yy

private theorem secondary_forbidden {S : Finset Plane} {d : ℝ}
    (hd : 0<d) (rk : (upper S d).card≤1) {v b a c w : Plane}
    (vS : v∈S) (bS : b∈S) (aS : a∈S) (cS : c∈S) (wS : w∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (bw : dist w b=d)
    (short : dist a c≤d) (redB : d<dist a b) (redW : d<dist w a)
    (px : P v b c d=P v b a d) (qy : Q v b c d= -Q v b a d) : False := by
  let u := P v b a d
  let s := Q v b a d
  let x := P v b w d
  let y := Q v b w d
  have unit : u^2+s^2=1 := (radius hd bv).trans (R_one hd av)
  have blue : (x-1)^2+y^2=1 := (from_pin hd bv).trans (R_one hd bw)
  have disk : x^2+y^2≤1 := (radius hd bv).trans_le (R_le hd (by
    rw [dist_comm]; exact inner_dist_le hd rk vS wS inn))
  have farPin := from_pin (z:=a) hd bv
  change (u-1)^2+s^2=R d a b at farPin
  have large := (R_gt hd a b).mpr redB
  have redLength : R d a b=2-2*u := by nlinarith only [unit,farPin]
  have neg : u<1/2 := by linarith
  have len := chart hd bv a c
  rw [px,qy] at len
  change (u-u)^2+(s- -s)^2=R d a c at len
  have short' : 4*s^2≤1 := by nlinarith only [len,R_le hd short]
  have wx := (chart hd bv w a).trans (R_red_eq hd rk wS aS aS bS ((R_gt hd w a).mpr redW) large)
  change (x-u)^2+(y-s)^2=R d a b at wx
  have forced := Erdos132.InnerRedCap.two_red_cap unit short' neg disk blue (wx.trans redLength)
  have cap := chart hd bv w c
  rw [px,qy,sub_neg_eq_add] at cap
  change (x-u)^2+(y+s)^2=R d w c at cap
  have wc : R d w c=2 := cap.symm.trans forced.1
  have eq := R_red_eq hd rk wS cS aS bS (by rw [wc]; norm_num) large
  linarith only [wc,eq,redLength,forced.2]

/- If the two chords from b to the other boundary neighbors are red and
their remaining chord is short, b has just the blue neighbor v. -/
theorem two_red_leaf {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b a c : Plane}
    (vS : v∈S) (bS : b∈S) (aS : a∈S) (cS : c∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (ac : a≠c)
    (short : dist a c≤d) (redA : d<dist a b) (redC : d<dist c b) :
    neighbors S d b={v} := by
  classical
  have same := R_red_eq hd rk aS bS cS bS ((R_gt hd a b).mpr redA) ((R_gt hd c b).mpr redC)
  obtain ⟨px,qy⟩ := reflect hd bv av cv ac same
  ext w
  constructor
  · intro hw
    obtain ⟨wS,wb⟩ := mem_filter.mp hw
    apply mem_singleton.mpr
    by_contra ne
    by_cases f : d<dist w a
    · exact secondary_forbidden hd rk vS bS aS cS wS inn bv av cv wb short redA f px qy
    have fc : d<dist w c := by
      apply (R_gt hd w c).mp
      have ua := (radius (z:=a) hd bv).trans (R_one hd av)
      have rwv := radius (z:=w) hd bv
      have bw := (from_pin (z:=w) hd bv).trans (R_one hd wb)
      have xw : 0<P v b w d := by nlinarith only [R_pos hd ne,rwv,bw]
      have fp := from_pin (z:=a) hd bv
      have ua' : 0<1-P v b a d := by nlinarith only [ua,fp,(R_gt hd a b).mpr redA]
      have near := R_le hd (le_of_not_gt f)
      have wa := chart hd bv w a
      have wc := chart hd bv w c
      rw [px,qy] at wc
      nlinarith only [near,wa,wc,bw,ua,mul_pos xw ua']
    exact secondary_forbidden hd rk vS bS cS aS wS inn bv cv av wb
      (by rwa [dist_comm]) redC fc px.symm (by rw [qy,neg_neg])
  · intro hw
    obtain rfl := mem_singleton.mp hw
    exact mem_filter.mpr ⟨vS,(dist_comm _ _).trans bv⟩

end Erdos132.InnerTwoRed
end

-- InnerEquilateral
section
/- Append after InnerTwoRed.lean. -/
namespace Erdos132.InnerEquilateral

open Finset Erdos132.RankOneInner Erdos132.InnerThreeOuter Erdos132.InnerTwoRed
open OMA.R_erdos_132_R2 (dist_sq_coords)
open scoped Classical

private theorem flank {v b a c : Plane} {d : ℝ} (hd : 0<d)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (ac : a≠c)
    (red : 1<R d a b) (same : R d a b=R d c b) (third : R d a b=R d a c) :
    P v b a d= -1/2 ∧ (Q v b a d)^2=3/4 ∧ R d a b=3 ∧
      P v b c d=P v b a d ∧ Q v b c d= -Q v b a d := by
  obtain ⟨px,qy⟩ := reflect hd bv av cv ac same
  have ua := (radius (z:=a) hd bv).trans (R_one hd av)
  have ab := from_pin (z:=a) hd bv
  have ca := chart hd bv a c
  rw [px,qy] at ca
  have factor : (P v b a d-1)*(2*P v b a d+1)=0 := by
    nlinarith only [ua,ab,ca,third]
  have mid : P v b a d= -1/2 := by
    rcases mul_eq_zero.mp factor with h|h
    · nlinarith only [h,ab,ua,red]
    · linarith
  rw [mid] at ua ab
  exact ⟨mid,by nlinarith only [ua],by nlinarith only [ua,ab],px,qy⟩

/- The longitudinal coordinate x of any second blue neighbor in the
equilateral case has a universal polynomial equation and a unique root
in the interval specified here. -/
theorem witness_location {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b a c w : Plane}
    (vS : v∈S) (bS : b∈S) (aS : a∈S) (cS : c∈S) (wS : w∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d) (wb : dist w b=d)
    (wv : w≠v) (ac : a≠c) (redA : d<dist a b) (redC : d<dist c b)
    (redAC : d<dist a c) :
    let x := P v b w d
    let y := Q v b w d
    6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 ∧ x^2+y^2=2*x ∧ R d a b=3 := by
  dsimp only
  let x := P v b w d
  let y := Q v b w d
  let s := Q v b a d
  have red := (R_gt hd a b).mpr redA
  have same := R_red_eq hd rk aS bS cS bS red ((R_gt hd c b).mpr redC)
  have third := R_red_eq hd rk aS bS aS cS red ((R_gt hd a c).mpr redAC)
  obtain ⟨u,sq,three,px,qy⟩ := flank hd bv av cv ac red same third
  change s^2=3/4 at sq
  have norm : x^2+y^2=R d w v := radius hd bv
  have blue : (x-1)^2+y^2=1 := (from_pin hd bv).trans (R_one hd wb)
  have rad : x^2+y^2=2*x := by nlinarith only [blue]
  have disk : 2*x≤1 := by
    have dd := inner_dist_le hd rk vS wS inn
    rw [dist_comm] at dd
    linarith only [R_le hd dd,norm,rad]
  have xpos : 0<x := by linarith only [R_pos hd wv,norm,rad]
  have wa := chart hd bv w a
  have wc := chart hd bv w c
  rw [px,qy,u] at wc
  rw [u] at wa
  change (x- -1/2)^2+(y-s)^2=R d w a at wa
  change (x- -1/2)^2+(y- -s)^2=R d w c at wc
  have fa : R d w a=1+3*x-2*s*y := by nlinarith only [rad,sq,wa]
  have fc : R d w c=1+3*x+2*s*y := by nlinarith only [rad,sq,wc]
  have tsq : (2-3*x)^2=3*y^2 := by
    have prod : (2*s*y)^2=3*y^2 := by
      calc
        (2*s*y)^2 = 4*s^2*y^2 := by ring
        _ = 3*y^2 := by rw [sq]; ring
    by_cases fr : 1<R d w a
    · have eq := (R_red_eq hd rk wS aS aS bS fr red).trans three
      have sg : 2-3*x= -(2*s*y) := by linarith only [fa,eq]
      simpa only [sg,neg_sq] using prod
    · have fr' : 1<R d w c := by linarith
      have eq := (R_red_eq hd rk wS cS aS bS fr' red).trans three
      have sg : 2-3*x=2*s*y := by linarith only [fc,eq]
      rw [sg]
      exact prod
  obtain ⟨eq,lo,hi⟩ := Erdos132.InnerRedCap.equilateral_location rad disk
    (show 3*x+(2-3*x)=2 by ring) tsq
  exact ⟨eq,lo,hi,rad,three⟩

theorem chart_reconstruct {v b : Plane} {d : ℝ} (hd : 0<d) (bv : dist b v=d) (w : Plane) :
    w 0-v 0=(b 0-v 0)*P v b w d-(b 1-v 1)*Q v b w d ∧
    w 1-v 1=(b 1-v 1)*P v b w d+(b 0-v 0)*Q v b w d := by
  constructor <;> unfold P Q X Y <;> field_simp [hd.ne'] <;> rw [←bv,dist_sq_coords] <;> ring

/- Matching longitudinal and signed transverse pin charts induce the same
similarity centered at v, hence multiply every squared mutual distance by
the common squared radial coordinate. -/
theorem same_chart_distance {v b c w t : Plane} {d : ℝ} (hd : 0<d)
    (bv : dist b v=d) (cv : dist c v=d)
    (px : P v c t d=P v b w d) (qy : Q v c t d=Q v b w d) :
    R d w t=((P v b w d)^2+(Q v b w d)^2)*R d b c := by
  obtain ⟨w0,w1⟩ := chart_reconstruct hd bv w
  obtain ⟨t0,t1⟩ := chart_reconstruct hd cv t
  rw [px,qy] at t0 t1
  have h0 : w 0-t 0=(b 0-c 0)*P v b w d-(b 1-c 1)*Q v b w d := by
    linear_combination w0-t0
  have h1 : w 1-t 1=(b 1-c 1)*P v b w d+(b 0-c 0)*Q v b w d := by
    linear_combination w1-t1
  unfold R
  rw [div_pow,div_pow,dist_sq_coords,dist_sq_coords]
  change ((w 0-t 0)^2+(w 1-t 1)^2)/d^2=_ 
  rw [h0,h1]
  ring

private theorem secondary {S : Finset Plane} {d : ℝ} {v b : Plane}
    (vS : v∈S) (bv : dist b v=d) (nonleaf : neighbors S d b≠{v}) :
    ∃ w∈S, dist w b=d ∧ w≠v := by
  classical
  by_contra! no
  apply nonleaf
  ext w
  constructor
  · intro hw
    obtain ⟨ws,wb⟩ := mem_filter.mp hw
    exact mem_singleton.mpr (no w ws wb)
  · intro hw
    obtain rfl := mem_singleton.mp hw
    exact mem_filter.mpr ⟨vS,(dist_comm _ _).trans bv⟩

private theorem pair_failure {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b c w t : Plane}
    (bS : b∈S) (cS : c∈S) (wS : w∈S) (tS : t∈S)
    (bv : dist b v=d) (cv : dist c v=d) (bc : R d b c=3)
    (L : let x:=P v b w d; let y:=Q v b w d;
      6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 ∧ x^2+y^2=2*x)
    (M : let x:=P v c t d; let y:=Q v c t d;
      6*x^2-9*x+2=0 ∧ 1/6<x ∧ x<1/2 ∧ x^2+y^2=2*x)
    (sign : (0≤Q v b w d) ↔ (0≤Q v c t d)) : False := by
  obtain ⟨lw,low,hig,rw'⟩ := L
  obtain ⟨lt',_,hit,rt⟩ := M
  have px := Erdos132.InnerRedCap.equilateral_unique lt' lw hit.le hig.le
  rw [px] at rt
  have sq : (Q v c t d)^2=(Q v b w d)^2 := by linarith only [rw',rt]
  have qy : Q v c t d=Q v b w d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact e
    · by_cases a : 0≤Q v b w d
      · have z := sign.mp a
        linarith
      · have z : ¬0≤Q v c t d := fun h => a (sign.mpr h)
        linarith
  have wt := same_chart_distance hd bv cv px qy
  rw [bc,rw'] at wt
  have upper : 1<R d w t := by linarith
  have eq := R_red_eq hd rk wS tS bS cS upper (by rw [bc]; norm_num)
  linarith

/- For an inner site with three mutually red blue neighbors, at least
one of these boundary neighbors is a blue leaf. -/
theorem equilateral_leaf {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v a b c : Plane}
    (vS : v∈S) (aS : a∈S) (bS : b∈S) (cS : c∈S) (inn : Inner S v)
    (av : dist a v=d) (bv : dist b v=d) (cv : dist c v=d)
    (ab : d<dist a b) (bc : d<dist b c) (ca : d<dist c a) :
    neighbors S d a={v} ∨ neighbors S d b={v} ∨ neighbors S d c={v} := by
  classical
  by_contra! no
  obtain ⟨wa,waS,waA,waV⟩ := secondary vS av no.1
  obtain ⟨wb,wbS,wbB,wbV⟩ := secondary vS bv no.2.1
  obtain ⟨wc,wcS,wcC,wcV⟩ := secondary vS cv no.2.2
  have ba : d<dist b a := by rwa [dist_comm]
  have cb : d<dist c b := by rwa [dist_comm]
  have ac : d<dist a c := by rwa [dist_comm]
  obtain ⟨ea,la,ha,ra,rba⟩ := witness_location hd rk vS aS bS cS waS inn av bv cv
    waA waV (dist_pos.mp (hd.trans bc)) ba ca bc
  obtain ⟨eb,lb,hb,rb,rcb⟩ := witness_location hd rk vS bS cS aS wbS inn bv cv av
    wbB wbV (dist_pos.mp (hd.trans ca)) cb ab ca
  obtain ⟨ec,lc,hc,rc,rac⟩ := witness_location hd rk vS cS aS bS wcS inn cv av bv
    wcC wcV (dist_pos.mp (hd.trans ab)) ac bc ab
  have badAB := pair_failure hd rk bS aS wbS waS bv av rba
    ⟨eb,lb,hb,rb⟩ ⟨ea,la,ha,ra⟩
  have badBC := pair_failure hd rk cS bS wcS wbS cv bv rcb
    ⟨ec,lc,hc,rc⟩ ⟨eb,lb,hb,rb⟩
  have badCA := pair_failure hd rk aS cS waS wcS av cv rac
    ⟨ea,la,ha,ra⟩ ⟨ec,lc,hc,rc⟩
  by_cases sa : 0≤Q v a wa d <;> by_cases sb : 0≤Q v b wb d <;> by_cases sc : 0≤Q v c wc d <;> tauto

end Erdos132.InnerEquilateral
end

-- InnerBoundaryLeaf
section
/- Append after InnerEquilateral.lean. -/
namespace Erdos132.InnerBoundaryLeaf

open Finset Erdos132.RankOneInner Erdos132.InnerThreeOuter Erdos132.InnerTwoRed
open OMA.R_erdos_132_R2 (exists_sandwich_of_three_on_circle)
open scoped Classical

private theorem ordered_dot {a s b t : ℝ}
    (au : a^2+s^2=1) (bu : b^2+t^2=1)
    (ah : 1/2≤a) (bh : 1/2≤b) (ab : b≤a) (positive : 0≤ s*t) :
    1/2≤a*b+s*t := by
  have a0 : 0≤a := by linarith
  have b0 : 0≤b := by linarith
  have a1 : a≤1 := (sq_le_sq₀ a0 (by norm_num : (0:ℝ)≤1)).mp (by nlinarith only [au,sq_nonneg s])
  have ss : s^2≤t^2 := by linarith only [(sq_le_sq₀ b0 a0).mpr ab,au,bu]
  have lower : s^2≤ s*t := (sq_le_sq₀ (sq_nonneg s) positive).mp (by
    nlinarith only [mul_le_mul_of_nonneg_left ss (sq_nonneg s)])
  nlinarith only [au,lower,bh,a1,mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr ab)]

/- Two unit flanks with short pin chords and the same transverse sign
have a short mutual chord. -/
theorem short_side_dot {a s b t : ℝ}
    (au : a^2+s^2=1) (bu : b^2+t^2=1)
    (ah : 1/2≤a) (bh : 1/2≤b) (positive : 0≤ s*t) :
    1/2≤a*b+s*t := by
  rcases le_total b a with h|h
  · exact ordered_dot au bu ah bh h positive
  · simpa only [mul_comm b a,mul_comm t s] using
      ordered_dot bu au bh ah h (by simpa only [mul_comm t s] using positive)

theorem one_red_impossible {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b a c : Plane}
    (bS : b∈S) (aS : a∈S) (cS : c∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d)
    (sa : dist b a≤d) (sc : dist b c≤d) (red : d<dist a c) : False := by
  have ua := (radius (z:=a) hd bv).trans (R_one hd av)
  have uc := (radius (z:=c) hd bv).trans (R_one hd cv)
  have ab := from_pin (z:=a) hd bv
  have cb := from_pin (z:=c) hd bv
  have ra := R_le hd (show dist a b≤d by rwa [dist_comm])
  have rc := R_le hd (show dist c b≤d by rwa [dist_comm])
  have ha : 1/2≤P v b a d := by nlinarith only [ua,ab,ra]
  have hc : 1/2≤P v b c d := by nlinarith only [uc,cb,rc]
  have neg : Q v b a d*Q v b c d<0 := by
    by_contra! n
    have dot := short_side_dot ua uc ha hc n
    have eq := chart hd bv a c
    nlinarith only [eq,ua,uc,dot,(R_gt hd a c).mpr red]
  have upper (z : Plane) (h : 0<Q v b z d) : 0<Y v b z := by
    simpa [Q,lt_div_iff₀ (sq_pos_of_pos hd)] using h
  have lower (z : Plane) (h : Q v b z d<0) : Y v b z<0 := by
    simpa [Q,div_lt_iff₀ (sq_pos_of_pos hd)] using h
  rcases mul_neg_iff.mp neg with ⟨pos,neg⟩|⟨neg,pos⟩
  · exact short_sandwich_impossible hd rk inn cS bS aS cv bv av sc sa (lower c neg) (upper a pos)
  · exact short_sandwich_impossible hd rk inn aS bS cS av bv cv sa sc (lower a neg) (upper c pos)

/- The three geometric cases imply that an inner vertex of blue degree
at least three has a blue neighbor of degree one. -/
theorem subset_has_leaf {S T : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v)
    (subset : T ⊆ neighbors S d v) (deg : 3≤T.card) : ∃ z∈T, neighbors S d z={v} := by
  classical
  have blue (z : Plane) (hz : z∈T) : dist z v=d := (mem_filter.mp (subset hz)).2
  obtain ⟨a,at',b,bt,c,ct,neg,pos⟩ := exists_sandwich_of_three_on_circle hd T deg blue
  change Y v b a<0 at neg
  change 0<Y v b c at pos
  have aS : a∈S := (mem_filter.mp (subset at')).1
  have bS : b∈S := (mem_filter.mp (subset bt)).1
  have cS : c∈S := (mem_filter.mp (subset ct)).1
  have av := blue a at'
  have bv := blue b bt
  have cv := blue c ct
  have zero : Y v b b=0 := by unfold Y; ring
  have ane : a≠b := fun h => lt_irrefl (0:ℝ) (by simpa only [h,zero] using neg)
  have bne : b≠c := fun h => lt_irrefl (0:ℝ) (by simpa only [←h,zero] using pos)
  have cne : c≠a := fun h => (not_lt_of_ge pos.le) (h.symm ▸ neg)
  by_cases ab : d<dist a b
  · by_cases bc : d<dist b c
    · by_cases ca : d<dist c a
      · rcases Erdos132.InnerEquilateral.equilateral_leaf hd rk vS aS bS cS inn av bv cv ab bc ca with
          h|h|h
        · exact ⟨a,at',h⟩
        · exact ⟨b,bt,h⟩
        · exact ⟨c,ct,h⟩
      · exact ⟨b,bt,two_red_leaf hd rk vS bS aS cS inn bv av cv cne.symm
          (by rw [dist_comm]; exact le_of_not_gt ca) ab (by rwa [dist_comm])⟩
    · by_cases ca : d<dist c a
      · exact ⟨a,at',two_red_leaf hd rk vS aS bS cS inn av bv cv bne
          (le_of_not_gt bc) (by rwa [dist_comm]) ca⟩
      · exact (one_red_impossible hd rk cS aS bS inn cv av bv
          (le_of_not_gt ca) (by rw [dist_comm]; exact le_of_not_gt bc) ab).elim
  · by_cases bc : d<dist b c
    · by_cases ca : d<dist c a
      · exact ⟨c,ct,two_red_leaf hd rk vS cS bS aS inn cv bv av ane.symm
          (by rw [dist_comm]; exact le_of_not_gt ab) bc (by rwa [dist_comm])⟩
      · exact (one_red_impossible hd rk aS bS cS inn av bv cv
          (le_of_not_gt ab) (by rw [dist_comm]; exact le_of_not_gt ca) bc).elim
    · by_cases ca : d<dist c a
      · exact (one_red_impossible hd rk bS cS aS inn bv cv av
          (le_of_not_gt bc) (by rw [dist_comm]; exact le_of_not_gt ab) ca).elim
      · exact (short_sandwich_impossible hd rk inn aS bS cS av bv cv
          (by rw [dist_comm]; exact le_of_not_gt ab) (le_of_not_gt bc) neg pos).elim

theorem exists_leaf_of_inner_three {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v)
    (deg : 3≤(neighbors S d v).card) : ∃ z∈S, neighbors S d z={v} := by
  obtain ⟨z,hz,leaf⟩ := subset_has_leaf hd rk vS inn (fun _ h => h) deg
  exact ⟨z,(mem_filter.mp hz).1,leaf⟩

/- At most two neighbors of an inner vertex can fail to be leaves,
regardless of the degrees of sites elsewhere in the configuration. -/
theorem nonleaf_blue_degree {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v) :
    ((neighbors S d v).filter (fun z => neighbors S d z≠{v})).card≤2 := by
  classical
  let T := (neighbors S d v).filter (fun z => neighbors S d z≠{v})
  change T.card≤2
  by_contra! h
  have subset : T ⊆ neighbors S d v := filter_subset _ _
  obtain ⟨z,hz,leaf⟩ := subset_has_leaf hd rk vS inn subset (by omega)
  exact (mem_filter.mp hz).2 leaf

theorem leaf_count_lower {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v) :
    (neighbors S d v).card-2≤((neighbors S d v).filter (fun z => neighbors S d z={v})).card := by
  classical
  have h := nonleaf_blue_degree hd rk vS inn
  have split := card_filter_add_card_filter_not (s:=neighbors S d v) (fun z => neighbors S d z={v})
  omega

/- In a minimum-blue-degree-two configuration, an inner vertex has
blue degree at most two. -/
theorem inner_blue_degree {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) (minimum : ∀ z∈S, 2≤(neighbors S d z).card)
    {v : Plane} (vS : v∈S) (inn : Inner S v) : (neighbors S d v).card≤2 := by
  by_contra! h
  obtain ⟨z,zS,hz⟩ := exists_leaf_of_inner_three hd rk vS inn (by omega)
  have deg := minimum z zS
  rw [hz,card_singleton] at deg
  omega

end Erdos132.InnerBoundaryLeaf
end

-- RankOneLens
section
namespace Erdos132.RankOneLens
open AffineSubspace EuclideanGeometry Module
open scoped Classical EuclideanSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- Two centers equidistant from x and y and the midpoint of x,y lie on their
common perpendicular bisector, which is a line in the plane. -/
theorem centers_collinear {p a x y : Plane} (hxy : x ≠ y)
    (hp : dist p x = dist p y) (ha : dist a x = dist a y) :
    Collinear ℝ ({a, p, midpoint ℝ x y} : Set Plane) := by
  let B := perpBisector x y
  have sub : affineSpan ℝ ({a, p, midpoint ℝ x y} : Set Plane) ≤ B := by
    apply affineSpan_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact mem_perpBisector_iff_dist_eq.mpr ha
    · exact mem_perpBisector_iff_dist_eq.mpr hp
    · exact midpoint_mem_perpBisector x y
  have bound := Submodule.finrank_mono (direction_le sub)
  rw [direction_affineSpan] at bound
  have one : finrank ℝ B.direction = 1 := by
    dsimp [B]
    rw [direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr hxy.symm)
  exact collinear_iff_finrank_le_one.mpr (bound.trans one.le)

/- If p sees two sites at the shorter radius d and a sees both at the longer
radius D, the two short-diagonal bounds force p inside the triangle a,x,y. -/
theorem center_between {p a x y : Plane} {d D : ℝ} (hxy : x ≠ y)
    (hpx : dist p x = d) (hpy : dist p y = d) (hax : dist a x = D) (hay : dist a y = D)
    (hdD : d < D) (hpa : dist p a ≤ d) (hdiam : dist x y ≤ D) :
    Wbtw ℝ a p (midpoint ℝ x y) := by
  let m := midpoint ℝ x y
  let s := dist x y / 2
  have hs : 0 < s := half_pos (dist_pos.mpr hxy)
  have hd : 0 ≤ d := by rw [← hpx]; exact dist_nonneg
  have hD : 0 ≤ D := hd.trans hdD.le
  have pSq : d^2 = (dist p m)^2 + s^2 := by
    have eqn := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq p x y
    rw [hpx, hpy] at eqn
    dsimp [m, s]
    linarith only [eqn]
  have aSq : D^2 = (dist a m)^2 + s^2 := by
    have eqn := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq a x y
    rw [hax, hay] at eqn
    dsimp [m, s]
    linarith only [eqn]
  have order : dist p m < dist a m := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    linarith only [pSq, aSq, (sq_lt_sq₀ hd hD).mpr hdD]
  have ha0 := lt_of_le_of_lt dist_nonneg order
  have hpadd : d ≤ dist p m + s := by
    apply (sq_le_sq₀ hd (add_nonneg dist_nonneg hs.le)).mp
    nlinarith only [pSq, mul_nonneg (dist_nonneg (x := p) (y := m)) hs.le]
  have haadd : D < dist a m + s := by
    apply (sq_lt_sq₀ hD (add_nonneg dist_nonneg hs.le)).mp
    nlinarith only [aSq, mul_pos ha0 hs]
  have col := centers_collinear hxy (hpx.trans hpy.symm) (hax.trans hay.symm)
  rcases col.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h
  · have between : dist p m + dist m a = dist p a := h.dist_add_dist
    rw [dist_comm m a] at between
    have diameter : 2 * s ≤ D := by dsimp [s]; linarith only [hdiam]
    exfalso
    linarith only [hpadd, haadd, between, hpa, diameter]
  · have between : dist m a + dist a p = dist m p := h.dist_add_dist
    rw [dist_comm m a, dist_comm m p] at between
    exfalso
    linarith only [order, between, dist_nonneg (x := a) (y := p)]

/- An extreme site p has at most one d-neighbor which is diametrical to
a prescribed site at distance at most d from p. -/
theorem common_neighbors_le_one (S : Finset Plane) {p a : Plane} {d D : ℝ}
    (ha : a ∈ S) (extreme : p ∉ convexHull ℝ ((S.erase p : Finset Plane) : Set Plane))
    (hd : 0 < d) (hdD : d < D) (hpa : dist p a ≤ d)
    (diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.filter (fun w => dist p w = d ∧ dist a w = D)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxS, hpx, hax⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hpy, hay⟩ := Finset.mem_filter.mp hy
  have ap : a ≠ p := by rintro rfl; linarith only [hpx, hax, hdD]
  have xp : x ≠ p := (dist_pos.mp (show 0 < dist p x by rw [hpx]; exact hd)).symm
  have yp : y ≠ p := (dist_pos.mp (show 0 < dist p y by rw [hpy]; exact hd)).symm
  let K := convexHull ℝ ((S.erase p : Finset Plane) : Set Plane)
  have inside {z : Plane} (hne : z ≠ p) (hz : z ∈ S) : z ∈ K :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hne, hz⟩)
  have conv : Convex ℝ K := convex_convexHull ℝ _
  have between := center_between hxy hpx hpy hax hay hdD hpa (diam x hxS y hyS)
  exact extreme (conv.mem_of_wbtw between (inside ap ha)
    (conv.midpoint_mem (inside xp hxS) (inside yp hyS)))

end Erdos132.RankOneLens
end

-- DiametralFlanks
section
namespace Erdos132.DiametralFlanks
open Erdos132.RankOneInner (Plane)
open Erdos132.RankOneMiddle (det)
open OMA.R_erdos_132_R2 (dist_sq_coords)

private noncomputable def axial (u w v : Plane) : ℝ :=
  (w.ofLp 0 - u.ofLp 0) * (v.ofLp 0 - u.ofLp 0) +
  (w.ofLp 1 - u.ofLp 1) * (v.ofLp 1 - u.ofLp 1)

private theorem polar (u w v : Plane) :
    2 * axial u w v = dist u w ^ 2 + dist u v ^ 2 - dist w v ^ 2 := by
  simp only [axial, dist_sq_coords]
  ring

private theorem metric (u w x y : Plane) :
    (axial u w x - axial u w y)^2 + (det u w x - det u w y)^2 =
      dist u w ^ 2 * dist x y ^ 2 := by
  simp only [axial, det, dist_sq_coords]
  ring

private theorem norm (u w v : Plane) :
    (axial u w v)^2 + (det u w v)^2 = dist u w ^ 2 * dist u v ^ 2 := by
  simp only [axial, det, dist_sq_coords]
  ring

private theorem oriented (u w b x : Plane) :
    dist u w ^ 2 * det u b x =
      axial u w b * det u w x - det u w b * axial u w x := by
  simp only [axial, det, dist_sq_coords]
  ring

/- Two red flanks on the blue circle about u are on opposite sides of the ray
towards a site b that is blue to both ends of the diameter u--w. -/
theorem separate {u w b x y : Plane} {d D : ℝ} (hd : 0 < d) (hD : d < D)
    (huw : dist u w = D) (hub : dist u b = d) (hwb : dist w b = d)
    (hux : dist u x = d) (huy : dist u y = d) (hwx : dist w x = D)
    (hwy : dist w y = D) (hxy : x ≠ y) :
    det u b x * det u b y < 0 := by
  let R := D^2
  let s := d^2
  let B := axial u w b
  let A := axial u w x
  let T := det u w b
  let V := det u w x
  have s_pos : 0 < s := sq_pos_of_pos hd
  have R_pos : 0 < R := sq_pos_of_pos (hd.trans hD)
  have s_lt : s < R := (sq_lt_sq₀ hd.le (hd.trans hD).le).mpr hD
  have pB : 2*B = R := by simpa [B, R, huw, hub, hwb] using polar u w b
  have pA : 2*A = s := by
    have h := polar u w x
    rw [huw, hux, hwx] at h
    dsimp [A, s]
    linarith only [h]
  have xeq : axial u w y = A := by
    have h := polar u w y
    rw [huw, huy, hwy] at h
    change 2*A = d^2 at pA
    linarith only [h, pA]
  have nb : B^2 + T^2 = R*s := by simpa [B, T, R, s, huw, hub] using norm u w b
  have nx : A^2 + V^2 = R*s := by simpa [A, V, R, s, huw, hux] using norm u w x
  have ny : A^2 + (det u w y)^2 = R*s := by simpa [xeq, R, s, huw, huy] using norm u w y
  have dy : det u w y ≠ V := by
    intro eqn
    have h := metric u w x y
    change (A - axial u w y)^2 + (V - det u w y)^2 = dist u w ^ 2 * dist x y ^ 2 at h
    rw [xeq, eqn, sub_self, sub_self, huw] at h
    have pos := mul_pos R_pos (sq_pos_of_pos (dist_pos.mpr hxy))
    change 0 < D^2 * dist x y ^ 2 at pos
    linarith only [h, pos]
  have yeq : det u w y = -V := by
    have f : (det u w y - V) * (det u w y + V) = 0 := by nlinarith only [nx, ny]
    rcases mul_eq_zero.mp f with first | second
    · exact False.elim (dy (sub_eq_zero.mp first))
    · linarith only [second]
  have order : A^2 < B^2 := (sq_lt_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have ox : R * det u b x = B*V - T*A := by
    simpa [R, B, V, T, A, huw] using oriented u w b x
  have oy : R * det u b y = B*(-V) - T*A := by
    simpa [R, B, T, huw, xeq, yeq] using oriented u w b y
  have identity : R^2 * (det u b x * det u b y) = (R*s) * (A^2 - B^2) := by
    calc _ = (R*det u b x) * (R*det u b y) := by ring
      _ = (B*V-T*A) * (B*(-V)-T*A) := by rw [ox, oy]
      _ = (R*s) * (A^2-B^2) := by linear_combination A^2 * nb - B^2 * nx
  have neg := mul_neg_of_pos_of_neg (mul_pos R_pos s_pos) (sub_neg.mpr order)
  by_contra! h
  linarith only [identity, neg, mul_nonneg (sq_nonneg R) h]

end Erdos132.DiametralFlanks
end

-- OrientedChord
section
namespace Erdos132.OrientedChord

open Erdos132.RankOneInner (Plane)
open Erdos132.RankOneMiddle (det)
open OMA.R_erdos_132_R2 (dist_sq_coords)

private theorem flip (u a b : Plane) : det u a b = -det u b a := by
  unfold det
  ring

/- The squared chord comparison expressed in the oriented coordinates of
DiametralFlanks. Equality of the two outer radii eliminates the only error
term in the polynomial identity. -/
private theorem shorter {u a b c : Plane} (radii : dist b u=dist c u)
    (orient : 0 < det u b c*(det u a b+det u a c)) : dist a b<dist a c := by
  let X := (b.ofLp 0-u.ofLp 0)+(c.ofLp 0-u.ofLp 0)
  let Y := (b.ofLp 1-u.ofLp 1)+(c.ofLp 1-u.ofLp 1)
  have identity : (dist a c^2-dist a b^2)*(X^2+Y^2)=4*(det u b c*(det u a b+det u a c)) := by
    have norm := congrArg (fun r : ℝ => r^2) radii
    simp only [dist_sq_coords] at norm
    simp only [dist_sq_coords,det]
    dsimp [X,Y]
    linear_combination
      (2*((a.ofLp 0-u.ofLp 0)*((b.ofLp 0-u.ofLp 0)+(c.ofLp 0-u.ofLp 0))+
          (a.ofLp 1-u.ofLp 1)*((b.ofLp 1-u.ofLp 1)+(c.ofLp 1-u.ofLp 1)))-
        (((b.ofLp 0-u.ofLp 0)+(c.ofLp 0-u.ofLp 0))^2+
          ((b.ofLp 1-u.ofLp 1)+(c.ofLp 1-u.ofLp 1))^2))*norm
  have pos : 0 < (dist a c^2-dist a b^2)*(X^2+Y^2) := by
    rw [identity]
    exact mul_pos (by norm_num) orient
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  by_contra! le
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
    (add_nonneg (sq_nonneg X) (sq_nonneg Y)))) pos

/- Three counterclockwise rays within an open semicircle have strictly
shorter consecutive chords than their endpoint chord on the common circle. -/
theorem chords {u a b c : Plane} {d : ℝ}
    (ha : dist a u=d) (hb : dist b u=d) (hc : dist c u=d)
    (hab : 0<det u a b) (hac : 0<det u a c) (hbc : 0<det u b c) :
    dist a b<dist a c ∧ dist b c<dist a c := by
  have reverse : 0 < det u b a*(det u c b+det u c a) := by
    rw [flip u b a,flip u c b,flip u c a]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hab)
      (add_neg (neg_neg_of_pos hbc) (neg_neg_of_pos hac))
  refine ⟨shorter (hb.trans hc.symm) (mul_pos hbc (add_pos hab hac)),?_⟩
  have h := shorter (u:=u) (a:=c) (b:=b) (c:=a) (hb.trans ha.symm) reverse
  simpa only [dist_comm c b,dist_comm c a] using h

end Erdos132.OrientedChord
end

-- FanOrder
section
namespace Erdos132.FanOrder
open Erdos132.RankOneInner (Plane Inner neighbors)
open Erdos132.RankOneMiddle (det)
open OMA.R_erdos_132_R2 (dist_sq_coords)
open scoped Classical

private noncomputable def X (A B : ℝ) (u v : Plane) : ℝ :=
  A * (v.ofLp 0 - u.ofLp 0) + B * (v.ofLp 1 - u.ofLp 1)

private noncomputable def Y (A B : ℝ) (u v : Plane) : ℝ :=
  A * (v.ofLp 1 - u.ofLp 1) - B * (v.ofLp 0 - u.ofLp 0)

/- Strict separation from the hull of the other sites gives a common positive
coordinate for the rays based at an extreme vertex. -/
private theorem positive_axes {S : Finset Plane} {u : Plane} (extreme : ¬ Inner S u) :
    ∃ A B : ℝ, ∀ v ∈ S.erase u, 0 < X A B u v := by
  classical
  obtain ⟨f, q, hu, hq⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ ((S.erase u : Finset Plane) : Set Plane))
    ((S.erase u).finite_toSet.isCompact_convexHull ℝ).isClosed extreme
  let e : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  let g : Plane := WithLp.toLp 2 ![(0 : ℝ), 1]
  refine ⟨f e, f g, ?_⟩
  intro v hv
  have h := hu.trans (hq v (subset_convexHull ℝ _ hv))
  have hvu : v - u = (v.ofLp 0 - u.ofLp 0) • e + (v.ofLp 1 - u.ofLp 1) • g := by
    ext i
    fin_cases i <;> simp [e, g, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  have hf := congrArg (fun z : Plane => f z) hvu
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hf
  dsimp [X]
  nlinarith only [h, hf]

private theorem radius {A B : ℝ} (u v : Plane) :
    X A B u v ^ 2 + Y A B u v ^ 2 = (A^2 + B^2) * dist v u ^ 2 := by
  simp only [X, Y, dist_sq_coords]
  ring

private theorem oriented {A B : ℝ} (u v w : Plane) :
    X A B u v * Y A B u w - X A B u w * Y A B u v = (A^2 + B^2) * det u v w := by
  simp only [X, Y, det]
  ring

private theorem separation {A B : ℝ} (u v w : Plane) :
    (X A B u v - X A B u w)^2 + (Y A B u v - Y A B u w)^2 =
      (A^2 + B^2) * dist v w ^ 2 := by
  simp only [X, Y, dist_sq_coords]
  ring

private theorem slope_injective {A B d : ℝ} {u v w : Plane} (scale : 0 < A^2 + B^2)
    (pv : 0 < X A B u v) (pw : 0 < X A B u w) (hv : dist v u = d) (hw : dist w u = d)
    (eqn : Y A B u v / X A B u v = Y A B u w / X A B u w) : v = w := by
  let k := Y A B u v / X A B u v
  have yv : Y A B u v = k * X A B u v := ((eq_div_iff pv.ne').mp rfl).symm
  have yw : Y A B u w = k * X A B u w := ((eq_div_iff pw.ne').mp eqn).symm
  have rv := radius (A := A) (B := B) u v
  have rw' := radius (A := A) (B := B) u w
  rw [yv, hv] at rv
  rw [yw, hw] at rw'
  have fact : ((X A B u v)^2 - (X A B u w)^2) * (1+k^2) = 0 := by
    linear_combination rv - rw'
  have positive : 0 < 1+k^2 := by positivity
  have squares := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right positive.ne')
  have xx := (sq_eq_sq₀ pv.le pw.le).mp squares
  have yy : Y A B u v = Y A B u w := by rw [yv, yw, xx]
  have h := separation (A := A) (B := B) u v w
  rw [xx, yy, sub_self, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  have z := (mul_eq_zero.mp h.symm).resolve_left scale.ne'
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp z)

/- Select any requested number of rays and list them with positive determinants
in increasing angular order. The separating halfplane makes the slope chart single-valued. -/
theorem select {S : Finset Plane} {u : Plane} {d : ℝ} {k : ℕ}
    (hd : 0 < d) (extreme : ¬Inner S u) (hk : 0 < k) (size : k ≤ (neighbors S d u).card) :
    ∃ v : Fin k → Plane, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
      (∀ i, dist (v i) u = d) ∧ ∀ i j, i < j → 0 < det u (v i) (v j) := by
  classical
  let P := neighbors S d u
  obtain ⟨A, B, pos⟩ := positive_axes extreme
  have hx {v : Plane} (hv : v ∈ P) : 0 < X A B u v := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hv
    exact pos v (Finset.mem_erase.mpr ⟨dist_pos.mp (he.symm ▸ hd), hs⟩)
  obtain ⟨v₀, h₀⟩ := Finset.card_pos.mp (hk.trans_le size)
  have scale : 0 < A^2+B^2 := by
    by_contra! h
    have a : A = 0 := sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg A, sq_nonneg B])
    have b : B = 0 := sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg A, sq_nonneg B])
    simpa [a, b, X] using hx h₀
  let key (v : Plane) := Y A B u v / X A B u v
  have inj : Set.InjOn key (P : Set Plane) := by
    intro v hv w hw e
    exact slope_injective scale (hx hv) (hx hw) (Finset.mem_filter.mp hv).2
      (Finset.mem_filter.mp hw).2 e
  have bound : k ≤ (P.image key).card := by rw [Finset.card_image_of_injOn inj]; exact size
  obtain ⟨I, hI, cardI⟩ := Finset.exists_subset_card_eq bound
  let f := I.orderEmbOfFin cardI
  have pick (i : Fin k) : ∃ v ∈ P, key v = f i :=
    Finset.mem_image.mp (hI (I.orderEmbOfFin_mem cardI i))
  choose v mem value using pick
  refine ⟨v, fun i j h => f.injective ((value i).symm.trans ((congrArg key h).trans (value j))),
    fun i => (Finset.mem_filter.mp (mem i)).1,
    fun i => (Finset.mem_filter.mp (mem i)).2, ?_⟩
  intro i j lt
  have e : key (v i) < key (v j) := by rw [value i, value j]; exact f.strictMono lt
  have he := (div_lt_div_iff₀ (hx (mem i)) (hx (mem j))).mp e
  have o := oriented (A := A) (B := B) u (v i) (v j)
  have hp : 0 < (A^2+B^2)*det u (v i) (v j) := by nlinarith only [he, o]
  exact (mul_pos_iff_of_pos_left scale).mp hp

end Erdos132.FanOrder
end

-- OuterFanCharge
section
namespace Erdos132.OuterFanCharge
open Erdos132.RankOneInner (Plane Inner neighbors)
open Erdos132.RankOneMiddle (det)
open scoped Classical

structure TopTwo (S : Finset Plane) (d D : ℝ) : Prop where
  positive : 0 < d
  strict : d < D
  diameter : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D
  larger : ∀ p ∈ S, ∀ q ∈ S, d < dist p q → dist p q = D

/- Two blue neighbors of u that are red to w must flank the common blue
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

/- If two flanks are on the other side from a, every second blue neighbor of b is red to a. -/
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

/- For a four-neighbor fan, the first middle point has degree at most two.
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

/- Five blue rays with two flanks on each side exhibit a blue leaf, including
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
    obtain rfl := Finset.mem_singleton.mp hw
    exact Finset.mem_filter.mpr ⟨hu, (dist_comm u b).trans hbu⟩

end Erdos132.OuterFanCharge
end

-- OuterDegrees
section
namespace Erdos132.OuterDegrees
open Erdos132.RankOneInner (Plane Inner neighbors)
open Erdos132.RankOneMiddle (det)
open Erdos132.OuterFanCharge (TopTwo)
open scoped Classical

private theorem reverse (u a b : Plane) : det u b a = -det u a b := by
  simp only [det]
  ring

theorem max_four {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    (minDeg : ∀ u ∈ S, 2 ≤ (neighbors S d u).card)
    (inner : ∀ u ∈ S, Inner S u → (neighbors S d u).card ≤ 2) :
    ∀ u ∈ S, (neighbors S d u).card ≤ 4 := by
  classical
  intro u hu
  by_contra! large
  have ext : ¬Inner S u := fun h => by have := inner u hu h; omega
  obtain ⟨v, inj, mem, distv, order⟩ := Erdos132.FanOrder.select top.positive ext
    (by decide : 0 < 5) large
  have back (i j : Fin 5) (h : i < j) : det u (v j) (v i) < 0 := by
    rw [reverse]
    exact neg_neg_of_pos (order i j h)
  have leaf := Erdos132.OuterFanCharge.five_middle_leaf top hu (mem 0) (mem 1) (mem 3) (mem 4)
    ext (inj.ne (by decide : (0 : Fin 5) ≠ 1)) (inj.ne (by decide : (3 : Fin 5) ≠ 4))
    (distv 2) (distv 0) (distv 1) (distv 3) (distv 4)
    (back 0 2 (by decide)) (back 1 2 (by decide)) (order 2 3 (by decide)) (order 2 4 (by decide))
  have h := minDeg (v 2) (mem 2)
  simp [leaf] at h

/- Both middle rays of a four-ray fan meet degree-two sites. The two chord
inequalities are stated jointly so the argument also applies at the last pin. -/
theorem two_neighbors {S : Finset Plane} {d D : ℝ} (top : TopTwo S d D)
    (minDeg : ∀ u ∈ S, 2 ≤ (neighbors S d u).card)
    (inner : ∀ u ∈ S, Inner S u → (neighbors S d u).card ≤ 2)
    (chords : ∀ {u a b c : Plane}, dist a u = d → dist b u = d → dist c u = d →
      0 < det u a b → 0 < det u a c → 0 < det u b c →
      dist a b < dist a c ∧ dist b c < dist a c)
    {u : Plane} (hu : u ∈ S) (four : (neighbors S d u).card = 4) :
    ∃ b ∈ neighbors S d u, ∃ c ∈ neighbors S d u,
      b ≠ c ∧ (neighbors S d b).card = 2 ∧ (neighbors S d c).card = 2 := by
  classical
  have ext : ¬Inner S u := fun h => by have := inner u hu h; omega
  obtain ⟨v, inj, mem, distv, order⟩ := Erdos132.FanOrder.select top.positive ext
    (by decide : 0 < 4) four.ge
  have back (i j : Fin 4) (h : i < j) : det u (v j) (v i) < 0 := by
    rw [reverse]
    exact neg_neg_of_pos (order i j h)
  have ab := (chords (distv 0) (distv 1) (distv 3)
    (order 0 1 (by decide)) (order 0 3 (by decide)) (order 1 3 (by decide))).1
  have ce := (chords (distv 0) (distv 2) (distv 3)
    (order 0 2 (by decide)) (order 0 3 (by decide)) (order 2 3 (by decide))).2
  have short (i j : Fin 4) (smaller : dist (v i) (v j) < dist (v 0) (v 3)) :
      dist (v i) (v j) ≤ d := by
    by_contra! h
    have r := top.larger _ (mem i) _ (mem j) h
    have diam := top.diameter _ (mem 0) _ (mem 3)
    linarith only [r, diam, smaller]
  have left := Erdos132.OuterFanCharge.four_middle_degree top hu (mem 0) (mem 2) (mem 3) ext
    (inj.ne (by decide : (2 : Fin 4) ≠ 3)) (inner (v 1) (mem 1))
    ((dist_comm (v 1) (v 0)).le.trans (short 0 1 ab))
    (distv 1) (distv 0) (distv 2) (distv 3)
    (mul_neg_of_neg_of_pos (back 0 1 (by decide)) (order 1 2 (by decide)))
    (mul_neg_of_neg_of_pos (back 0 1 (by decide)) (order 1 3 (by decide)))
    (mul_nonneg (order 1 2 (by decide)).le (order 1 3 (by decide)).le)
  have right := Erdos132.OuterFanCharge.four_middle_degree top hu (mem 3) (mem 0) (mem 1) ext
    (inj.ne (by decide : (0 : Fin 4) ≠ 1)) (inner (v 2) (mem 2)) (short 2 3 ce)
    (distv 2) (distv 3) (distv 0) (distv 1)
    (mul_neg_of_pos_of_neg (order 2 3 (by decide)) (back 0 2 (by decide)))
    (mul_neg_of_pos_of_neg (order 2 3 (by decide)) (back 1 2 (by decide)))
    (mul_nonneg_of_nonpos_of_nonpos (back 0 2 (by decide)).le (back 1 2 (by decide)).le)
  exact ⟨v 1, Finset.mem_filter.mpr ⟨mem 1, distv 1⟩,
    v 2, Finset.mem_filter.mpr ⟨mem 2, distv 2⟩, inj.ne (by decide : (1 : Fin 4) ≠ 2),
    left.antisymm (minDeg _ (mem 1)), right.antisymm (minDeg _ (mem 2))⟩

end Erdos132.OuterDegrees
end

-- SecondDistanceAssembly
section
namespace Erdos132.SecondDistanceAssembly
open Erdos132.RankOneInner (Plane Inner neighbors upper)
open Erdos132.RankOneMiddle (det)
open Erdos132.OuterFanCharge (TopTwo)
open scoped Classical

private theorem top_of_rank {S : Finset Plane} {d : ℝ} (hd : 0 < d)
    (rankOne : (upper S d).card = 1) : ∃ D, TopTwo S d D := by
  classical
  obtain ⟨D, hD⟩ := Finset.card_eq_one.mp rankOne
  have hmem : D ∈ upper S d := hD.symm ▸ Finset.mem_singleton_self D
  have above : d < D := (Finset.mem_filter.mp hmem).2
  have unique (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S) (gt : d < dist x y) :
      dist x y = D := by
    have h := Erdos132.RankOneInner.realized_upper hx hy gt hd
    rw [hD, Finset.mem_singleton] at h
    exact h
  refine ⟨D, hd, above, ?_, unique⟩
  intro x hx y hy
  by_cases h : d < dist x y
  · exact (unique x hx y hy h).le
  · exact (le_of_not_gt h).trans above.le

/- The entire canonical second-distance estimate reduces to the two local
plane facts, namely the inner-vertex leaf and strict chord order on three rays. -/
theorem of_inner_and_chords
    (inside : ∀ {S : Finset Plane} {d : ℝ}, 0 < d → (upper S d).card ≤ 1 →
      (∀ z ∈ S, 2 ≤ (neighbors S d z).card) →
      ∀ {v}, v ∈ S → Inner S v → (neighbors S d v).card ≤ 2)
    (chords : ∀ {u a b c : Plane} {d : ℝ}, dist a u = d → dist b u = d → dist c u = d →
      0 < det u a b → 0 < det u a c → 0 < det u b c →
      dist a b < dist a c ∧ dist b c < dist a c) :
    OMA.R_erdos_132_R2_H1_R1.H1 := by
  classical
  apply Erdos132.SecondDistanceCore.second_distance_of_core
  intro S d hd rankOne coreMin _ _
  have eql (v : Plane) : Erdos132.SecondDistanceCore.neighbors
      (fun x y => dist x y = d) S v = neighbors S d v := by
    ext w
    simp only [Erdos132.SecondDistanceCore.neighbors, neighbors, Finset.mem_filter]
    rw [dist_comm v w]
  have minDeg (v : Plane) (hv : v ∈ S) : 2 ≤ (neighbors S d v).card := by
    simpa only [eql] using coreMin v hv
  have inner (v : Plane) (hv : v ∈ S) : Inner S v → (neighbors S d v).card ≤ 2 := inside hd (show (upper S d).card ≤ 1 from rankOne.le)
    minDeg hv
  obtain ⟨D, top⟩ := top_of_rank hd (show (upper S d).card = 1 from rankOne)
  let R (x y : Plane) := dist y x = d
  have symm (x : Plane) (_ : x ∈ S) (y : Plane) (_ : y ∈ S) (h : R x y) : R y x :=
    (dist_comm x y).trans h
  have bound := Erdos132.DegreeFourCharge.ordered_bound S R symm
    (Erdos132.OuterDegrees.max_four top minDeg inner) (by
      intro u hu four
      obtain ⟨b, hb, c, hc, hbc, db, dc⟩ := Erdos132.OuterDegrees.two_neighbors top
        minDeg inner chords hu four
      obtain ⟨bS, bu⟩ := Finset.mem_filter.mp hb
      obtain ⟨cS, cu⟩ := Finset.mem_filter.mp hc
      exact ⟨b, bS, c, cS, hbc, bu, cu, db, dc⟩)
  have flip : S.offDiag.filter (fun p => R p.1 p.2) =
      S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, R]
    rw [dist_comm y x]
  rw [flip] at bound
  exact bound

end Erdos132.SecondDistanceAssembly
end

/-- The rank-one distance bound of Vesztergombi (1987). -/
theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1.H1 :=
  Erdos132.SecondDistanceAssembly.of_inner_and_chords
    Erdos132.InnerBoundaryLeaf.inner_blue_degree Erdos132.OrientedChord.chords
