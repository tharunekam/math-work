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

/-- Any non-extreme site is incident only to distances at most d. -/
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

/-- Every rank-zero or rank-one edge has an extreme endpoint. -/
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

/-- If the two flanking neighbors are inner, the middle neighbor is a leaf. -/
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

/-- An excess of inner neighbors exhibits a deletable degree-one vertex. -/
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

/-- A second useful restriction: a middle neighbor cannot have two inner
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

#print axioms realized_upper
#print axioms inner_dist_le
#print axioms edge_has_outer
#print axioms sandwich_leaf
#print axioms exists_leaf_of_three_inner
#print axioms inner_degree_le_two
#print axioms middle_no_other_inner
end Erdos132.RankOneInner
