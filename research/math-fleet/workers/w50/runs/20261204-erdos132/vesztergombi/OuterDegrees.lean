import FanOrder
import OuterFanCharge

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

/-- Both middle rays of a four-ray fan meet degree-two sites. The two chord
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

#print axioms Erdos132.OuterDegrees.max_four
#print axioms Erdos132.OuterDegrees.two_neighbors
end Erdos132.OuterDegrees
