import HookContentAlgorithm
import Mathlib.Data.Finset.Prod

namespace TableauFleet

/-- The lower-left rectangle supplied by the Young property contains at
least as many cells as the number of vertices on a shortest monotone path. -/
theorem hcRank_succ_le_card {μ : YoungDiagram} {c : Cell} (h : c ∈ μ) :
    hcRank c + 1 ≤ μ.cells.card := by
  obtain ⟨i,j⟩ := c
  let box := (Finset.range (i+1)).product (Finset.range (j+1))
  have sub : box ⊆ μ.cells := by
    rintro ⟨r,k⟩ hz
    obtain ⟨hr,hk⟩ := Finset.mem_product.mp hz
    exact μ.up_left_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h
  have hb := Finset.card_le_card sub
  have hc : box.card = (i+1)*(j+1) := by
    calc
      box.card = (Finset.range (i+1)).card * (Finset.range (j+1)).card := Finset.card_product _ _
      _ = _ := by simp
  rw [hc] at hb
  change i+j+1 ≤ μ.cells.card
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hb
  omega

/-- Reverse-slide direction with the same protected left boundary as HC*. -/
def hcBackDir (s : Finset Cell) (t : HCGrid) (pivot c : Cell) : HCDirection :=
  hcBackwardChoice
    (if pivot.2 < c.2 then hcRead s t (c.1,c.2-1) else none)
    (if 0 < c.1 then hcRead s t (c.1-1,c.2) else none)

theorem hcBackDir_left {s : Finset Cell} {t : HCGrid} {p c : Cell}
    (h : hcBackDir s t p c = .right) : p.2 < c.2 := by
  by_contra hn
  simp only [hcBackDir, if_neg hn] at h
  cases he : (if 0 < c.1 then hcRead s t (c.1-1,c.2) else none) <;>
    simp [he, hcBackwardChoice] at h

theorem hcBackDir_up {s : Finset Cell} {t : HCGrid} {p c : Cell}
    (h : hcBackDir s t p c = .down) : 0 < c.1 := by
  by_contra hn
  simp only [hcBackDir, if_neg hn] at h
  cases he : (if p.2 < c.2 then hcRead s t (c.1,c.2-1) else none) <;>
    simp [he, hcBackwardChoice] at h

private theorem hcBackDir_advances {μ : YoungDiagram} {t : HCGrid} {p c : Cell}
    (hc : c ∈ μ) (hj : p.2 ≤ c.2) (hi : p.1 ≤ c.1) (hne : c ≠ p) :
    hcBackDir μ.cells t p c ≠ .stop := by
  have left : (c.1,c.2-1) ∈ μ.cells := μ.up_left_mem le_rfl (Nat.sub_le _ _) hc
  have up : (c.1-1,c.2) ∈ μ.cells := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc
  have readLeft : hcRead μ.cells t (c.1,c.2-1) = some (t (c.1,c.2-1)) := if_pos left
  have readUp : hcRead μ.cells t (c.1-1,c.2) = some (t (c.1-1,c.2)) := if_pos up
  by_cases col : p.2 < c.2
  · by_cases row : 0 < c.1
    · simp only [hcBackDir, if_pos col, if_pos row, readLeft, readUp, hcBackwardChoice]
      split <;> decide
    · simp [hcBackDir,col,row,readLeft,hcBackwardChoice]
  · have eqc : c.2 = p.2 := by omega
    have row : 0 < c.1 := by
      by_contra h
      apply hne
      exact Prod.ext (by omega) eqc
    simp [hcBackDir,col,row,readUp,hcBackwardChoice]

/-- A reverse path may move to smaller columns. If it is sitting on a
column's lower row bound, it must move left or finish. This is the barrier
condition used after a previous reverse slide. -/
structure HCBackBarrier (μ : YoungDiagram) (t : HCGrid) (pivot : Cell)
    (maxCol : ℕ) (floor : ℕ → ℕ) : Prop where
  mono : Monotone floor
  base : floor pivot.2 = pivot.1
  no_up : ∀ c ∈ μ, pivot.2 ≤ c.2 → c.2 ≤ maxCol → c.1 = floor c.2 →
    c ≠ pivot → hcBackDir μ.cells t pivot c ≠ .down

/-- Enforce the barrier on the actual optional reverse algorithm, proving
that it succeeds and that every vertex stays on its permitted side. -/
theorem hcBackPath_in_barrier {μ : YoungDiagram} {t : HCGrid} {pivot : Cell}
    {maxCol : ℕ} {floor : ℕ → ℕ} (bar : HCBackBarrier μ t pivot maxCol floor)
    (fuel : ℕ) (start : Cell) (hc : start ∈ μ)
    (lo : pivot.2 ≤ start.2) (hi : start.2 ≤ maxCol) (hr : floor start.2 ≤ start.1)
    (room : hcRank start ≤ fuel) :
    ∃ path, hcBackPath μ.cells t pivot fuel start = some path ∧
      ∀ c ∈ path, c ∈ μ ∧ pivot.2 ≤ c.2 ∧ c.2 ≤ maxCol ∧ floor c.2 ≤ c.1 := by
  induction fuel generalizing start with
  | zero =>
    have hp : pivot.1 ≤ start.1 := bar.base ▸ ((bar.mono lo).trans hr)
    have rank : start.1 + start.2 ≤ 0 := room
    have hit : start = pivot := Prod.ext (by omega) (by omega)
    refine ⟨[start],by simp [hcBackPath,hit],?_⟩
    intro c hm
    have : c = start := List.mem_singleton.mp hm
    subst c
    exact ⟨hc,lo,hi,hr⟩
  | succ n ih =>
    by_cases hit : start = pivot
    · refine ⟨[start],by simp [hcBackPath,hit],?_⟩
      intro c hm
      have : c = start := List.mem_singleton.mp hm
      subst c
      exact ⟨hc,lo,hi,hr⟩
    have hp : pivot.1 ≤ start.1 := bar.base ▸ ((bar.mono lo).trans hr)
    have good : ¬ (start.1 < pivot.1 ∨ start.2 < pivot.2) := by omega
    have rank : start.1+start.2 ≤ n+1 := room
    cases dir : hcBackDir μ.cells t pivot start with
    | stop => exact ((hcBackDir_advances hc lo hp hit) dir).elim
    | right =>
      have step := hcBackDir_left dir
      let b : Cell := (start.1,start.2-1)
      have hb : b ∈ μ := μ.up_left_mem le_rfl (Nat.sub_le _ _) hc
      have blo : pivot.2 ≤ b.2 := by dsimp [b]; omega
      have dec : b.2 ≤ start.2 := Nat.sub_le _ _
      have br : floor b.2 ≤ b.1 := (bar.mono dec).trans hr
      have room' : hcRank b ≤ n := by dsimp [hcRank,b]; omega
      obtain ⟨tail,ht,hw⟩ := ih b hb blo (dec.trans hi) br room'
      refine ⟨start :: tail,?_,?_⟩
      · unfold hcBackDir at dir
        change hcBackPath μ.cells t pivot n (start.1,start.2-1) = some tail at ht
        simp only [hcBackPath,if_neg hit,if_neg good,dir,ht,Option.map_some]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hc,lo,hi,hr⟩
        · exact hw z hz
    | down =>
      have step := hcBackDir_up dir
      have strict : floor start.2 < start.1 := by
        by_contra hn
        exact (bar.no_up start hc lo hi (by omega) hit) dir
      let b : Cell := (start.1-1,start.2)
      have hb : b ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc
      have br : floor b.2 ≤ b.1 := by dsimp [b]; omega
      have room' : hcRank b ≤ n := by dsimp [hcRank,b]; omega
      obtain ⟨tail,ht,hw⟩ := ih b hb lo hi br room'
      refine ⟨start :: tail,?_,?_⟩
      · unfold hcBackDir at dir
        change hcBackPath μ.cells t pivot n (start.1-1,start.2) = some tail at ht
        simp only [hcBackPath,if_neg hit,if_neg good,dir,ht,Option.map_some]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hc,lo,hi,hr⟩
        · exact hw z hz

/-- Every in-shape candidate weakly to the right of a top-row pivot has a
successful reverse path, with the exact fuel used by hcPickPath. -/
theorem hcBackPath_firstRow {μ : YoungDiagram} (t : HCGrid) (j : ℕ) (start : Cell)
    (hc : start ∈ μ) (hj : j ≤ start.2) :
    ∃ path, hcBackPath μ.cells t (0,j) (μ.cells.card + 1) start = some path := by
  have bar : HCBackBarrier μ t (0,j) start.2 (fun _ => 0) :=
    ⟨fun _ _ _ => le_rfl,rfl,by
      intro c _ _ _ he _ dir
      have h := hcBackDir_up dir
      omega⟩
  have bound := hcRank_succ_le_card hc
  obtain ⟨path,hs,_⟩ := hcBackPath_in_barrier bar (μ.cells.card+1) start hc hj le_rfl
    (Nat.zero_le _) (by omega)
  exact ⟨path,hs⟩

end TableauFleet
