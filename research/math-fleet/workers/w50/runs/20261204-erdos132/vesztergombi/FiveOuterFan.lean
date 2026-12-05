import RankOneLens
import RankOneMiddle
import OMAReductions.R_erdos_132_R2

namespace Erdos132.FiveOuterFan
open Erdos132.RankOneMiddle (det)
open Erdos132.RankOneInner (Plane Inner neighbors)
open scoped Classical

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
    have pair {x y : Plane} (hx : x ∈ S) (hy : y ∈ S)
        (dx : dist x u = d) (dy : dist y u = d)
        (left : det u b x < 0) (right : 0 < det u b y) : dist w x = D ∨ dist w y = D := by
      rcases OMA.R_erdos_132_R2.three_neighbor_gt hd dx hbu dy hwb ne left right with l | r
      · exact Or.inl (large _ hwS _ hx l)
      · exact Or.inr (large _ hwS _ hy r)
    have ae := pair ha he hau heu hba hbe
    have af := pair ha hf hau hfu hba hbf
    have ce := pair hc he hcu heu hbc hbe
    have cf := pair hc hf hcu hfu hbc hbf
    by_cases ra : dist w a = D
    · by_cases rc : dist w c = D
      · exact clash ha hc hac hau hcu ra rc
      · exact clash he hf hef heu hfu (ce.resolve_left rc) (cf.resolve_left rc)
    · exact clash he hf hef heu hfu (ae.resolve_left ra) (af.resolve_left ra)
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

#print axioms Erdos132.FiveOuterFan.middle_neighbors
end Erdos132.FiveOuterFan
