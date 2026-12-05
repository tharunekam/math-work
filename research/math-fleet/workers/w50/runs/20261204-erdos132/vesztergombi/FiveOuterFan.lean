import DiametralFlanks
import RankOneLens
import RankOneMiddle
import OMAReductions.R_erdos_132_R2

namespace Erdos132.FiveOuterFan
open Erdos132.RankOneMiddle (det)
open Erdos132.RankOneInner (Plane Inner neighbors)
open scoped Classical

private theorem flank_alternative (S : Finset Plane) {u w b a c e f : Plane} {d D : ℝ}
    (hd : 0 < d) (hw : w ∈ S) (hwb : dist w b = d) (hne : w ≠ u)
    (large : ∀ x ∈ S, ∀ y ∈ S, d < dist x y → dist x y = D)
    (ha : a ∈ S) (hc : c ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hbu : dist b u = d) (hau : dist a u = d) (hcu : dist c u = d)
    (heu : dist e u = d) (hfu : dist f u = d)
    (hba : det u b a < 0) (hbc : det u b c < 0)
    (hbe : 0 < det u b e) (hbf : 0 < det u b f) :
    (dist w a = D ∧ dist w c = D) ∨ (dist w e = D ∧ dist w f = D) := by
  have pair {x y : Plane} (hx : x ∈ S) (hy : y ∈ S)
      (dx : dist x u = d) (dy : dist y u = d)
      (left : det u b x < 0) (right : 0 < det u b y) : dist w x = D ∨ dist w y = D := by
    rcases OMA.R_erdos_132_R2.three_neighbor_gt hd dx hbu dy hwb hne left right with l | r
    · exact Or.inl (large _ hw _ hx l)
    · exact Or.inr (large _ hw _ hy r)
  by_cases ra : dist w a = D
  · by_cases rc : dist w c = D
    · exact Or.inl ⟨ra, rc⟩
    · exact Or.inr ⟨(pair hc he hcu heu hbc hbe).resolve_left rc,
        (pair hc hf hcu hfu hbc hbf).resolve_left rc⟩
  · exact Or.inr ⟨(pair ha he hau heu hba hbe).resolve_left ra,
      (pair ha hf hau hfu hba hbf).resolve_left ra⟩

/-- With at least two flanks on each side of b, every other blue neighbor of b
has to be red to the defining vertex u. Consequently there is at most one. -/
theorem middle_neighbors (S : Finset Plane) {u b a c e f : Plane} {d D : ℝ}
    (hd : 0 < d) (lt : d < D)
    (diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (large : ∀ x ∈ S, ∀ y ∈ S, d < dist x y → dist x y = D)
    (hu : u ∈ S) (ha : a ∈ S) (hc : c ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (outerU : ¬Inner S u) (outerB : ¬Inner S b)
    (hac : a ≠ c) (hef : e ≠ f)
    (hbu : dist b u = d) (hau : dist a u = d) (hcu : dist c u = d)
    (heu : dist e u = d) (hfu : dist f u = d)
    (hba : det u b a < 0) (hbc : det u b c < 0)
    (hbe : 0 < det u b e) (hbf : 0 < det u b f) :
    (∀ w ∈ neighbors S d b, w ≠ u → dist u w = D) ∧ (neighbors S d b).card ≤ 2 := by
  classical
  have red (w : Plane) (hw : w ∈ neighbors S d b) (ne : w ≠ u) : dist u w = D := by
    obtain ⟨hwS, hwb⟩ := Finset.mem_filter.mp hw
    apply large _ hu _ hwS
    by_contra! short
    have uniq := Erdos132.RankOneLens.common_neighbors_le_one S hwS outerU hd lt short diam
    have clash {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (nxy : x ≠ y)
        (dx : dist x u = d) (dy : dist y u = d)
        (rx : dist w x = D) (ry : dist w y = D) : False := by
      exact nxy (Finset.card_le_one.mp uniq _
        (Finset.mem_filter.mpr ⟨hx, (dist_comm u x).trans dx, rx⟩) _
        (Finset.mem_filter.mpr ⟨hy, (dist_comm u y).trans dy, ry⟩))
    rcases flank_alternative S hd hwS hwb ne large ha hc he hf hbu hau hcu heu hfu
        hba hbc hbe hbf with ⟨ra, rc⟩ | ⟨re, rf⟩
    · exact clash ha hc hac hau hcu ra rc
    · exact clash he hf hef heu hfu re rf
  refine ⟨red, ?_⟩
  let F := S.filter (fun w => dist b w = d ∧ dist u w = D)
  have small : F.card ≤ 1 :=
    Erdos132.RankOneLens.common_neighbors_le_one S hu outerB hd lt hbu.le diam
  have subset : neighbors S d b ⊆ insert u F := by
    intro w hw
    by_cases eqn : w = u
    · exact Finset.mem_insert.mpr (Or.inl eqn)
    · obtain ⟨hwS, hwb⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hwS, (dist_comm b w).trans hwb, red w hw eqn⟩))
  have le := Finset.card_le_card subset
  have n := Finset.card_insert_le u F
  omega

theorem middle_is_leaf (S : Finset Plane) {u b a c e f : Plane} {d D : ℝ}
    (hd : 0 < d) (lt : d < D)
    (diam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (large : ∀ x ∈ S, ∀ y ∈ S, d < dist x y → dist x y = D)
    (hu : u ∈ S) (ha : a ∈ S) (hc : c ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (outerU : ¬Inner S u) (outerB : ¬Inner S b)
    (hac : a ≠ c) (hef : e ≠ f)
    (hbu : dist b u = d) (hau : dist a u = d) (hcu : dist c u = d)
    (heu : dist e u = d) (hfu : dist f u = d)
    (hba : det u b a < 0) (hbc : det u b c < 0)
    (hbe : 0 < det u b e) (hbf : 0 < det u b f) :
    neighbors S d b = {u} := by
  classical
  have red := (middle_neighbors S hd lt diam large hu ha hc he hf outerU outerB hac hef
    hbu hau hcu heu hfu hba hbc hbe hbf).1
  ext w
  constructor
  · intro hw
    apply Finset.mem_singleton.mpr
    by_contra ne
    obtain ⟨hwS, hwb⟩ := Finset.mem_filter.mp hw
    have huw := red w hw ne
    have hub := (dist_comm u b).trans hbu
    rcases flank_alternative S hd hwS hwb ne large ha hc he hf hbu hau hcu heu hfu
        hba hbc hbe hbf with ⟨ra, rc⟩ | ⟨re, rf⟩
    · have h := Erdos132.DiametralFlanks.separate hd lt huw hub hwb
        ((dist_comm u a).trans hau) ((dist_comm u c).trans hcu) ra rc hac
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hba.le hbc.le)) h
    · have h := Erdos132.DiametralFlanks.separate hd lt huw hub hwb
        ((dist_comm u e).trans heu) ((dist_comm u f).trans hfu) re rf hef
      exact (not_lt_of_ge (mul_nonneg hbe.le hbf.le)) h
  · intro hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact Finset.mem_filter.mpr ⟨hu, (dist_comm u b).trans hbu⟩

#print axioms Erdos132.FiveOuterFan.middle_is_leaf

#print axioms Erdos132.FiveOuterFan.middle_neighbors
end Erdos132.FiveOuterFan
