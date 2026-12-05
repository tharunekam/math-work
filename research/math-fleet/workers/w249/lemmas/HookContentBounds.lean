import HookContentHookBounds

/-! # Content bounds preserved throughout the bounded hook–content algorithm -/

namespace TableauFleet

def hcFloor (c : Cell) : ℤ := 1 + (c.1 : ℤ) - c.2

def HCContentAdmissible (s : Finset Cell) (k : ℕ) (t : HCGrid) : Prop :=
  ∀ c ∈ s, hcFloor c ≤ t c ∧ t c ≤ (k : ℤ)

theorem hcForward_right_lt (s x : ℤ) (down : Option ℤ)
    (h : hcForwardChoice s (some x) down = .right) : x < s := by
  cases down with
  | none =>
    by_contra! hn
    simp [hcForwardChoice, hn] at h
  | some y =>
    by_contra! hn
    by_cases hy : s < y
    · simp [hcForwardChoice, hn, hy] at h
    · have bad : ¬ x + 1 < y := by omega
      simp [hcForwardChoice, hn, hy, bad] at h

theorem hcForward_down_le (s y : ℤ) (right : Option ℤ)
    (h : hcForwardChoice s right (some y) = .down) : y ≤ s := by
  cases right with
  | none =>
    by_contra! hn
    simp [hcForwardChoice, hn] at h
  | some x =>
    by_contra! hn
    by_cases hx : s ≤ x
    · simp [hcForwardChoice, hn, hx] at h
    · have small : x + 1 < y := by omega
      simp [hcForwardChoice, hn, hx, small] at h

private theorem hcRight_bounds {s : Finset Cell} {k : ℕ} {t : HCGrid} {c : Cell}
    (hc : c ∈ s) (hr : hcRight c ∈ s) (hlt : t (hcRight c) < t c)
    (hb : HCContentAdmissible s k t) :
    HCContentAdmissible s k (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 t) := by
  have hp := hb c hc
  have hx := hb (hcRight c) hr
  have floorRight : hcFloor (hcRight c) = hcFloor c - 1 := by
    simp [hcFloor, hcRight]
    omega
  intro z hz
  by_cases he : z = c
  · subst z
    simp only [hcSlideEdge, Equiv.coe_fn_mk]
    omega
  by_cases he' : z = hcRight c
  · subst z
    rw [hcSlideEdge_target]
    omega
  · simpa [hcSlideEdge, he, he'] using hb z hz

private theorem hcDown_bounds {s : Finset Cell} {k : ℕ} {t : HCGrid} {c : Cell}
    (hc : c ∈ s) (hd : hcDown c ∈ s) (hle : t (hcDown c) ≤ t c)
    (hb : HCContentAdmissible s k t) :
    HCContentAdmissible s k (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) t) := by
  have hp := hb c hc
  have hy := hb (hcDown c) hd
  have floorDown : hcFloor (hcDown c) = hcFloor c + 1 := by
    simp [hcFloor, hcDown]
    omega
  intro z hz
  by_cases he : z = c
  · subst z
    simp only [hcSlideEdge, Equiv.coe_fn_mk]
    omega
  by_cases he' : z = hcDown c
  · subst z
    rw [hcSlideEdge_target]
    omega
  · simpa [hcSlideEdge, he, he'] using hb z hz

/-- A forward slide preserves both integer bounds at every cell, even before
the order conditions of a semistandard tableau have been established. -/
theorem hcWalk_content_admissible (s : Finset Cell) (k fuel : ℕ) (t : HCGrid) (c : Cell)
    (hc : c ∈ s) (hb : HCContentAdmissible s k t) :
    HCContentAdmissible s k (hcForwardWalk s fuel t c).1 := by
  induction fuel generalizing t c with
  | zero => exact hb
  | succ n ih =>
    cases ch : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => simpa only [hcForwardWalk, ch] using hb
    | right =>
      have hr := hcRightSupported s t c ch
      have hx : hcRead s t (hcRight c) = some (t (hcRight c)) := if_pos hr
      have small := hcForward_right_lt _ _ _ (hx ▸ ch)
      simp only [hcForwardWalk, ch]
      exact ih _ _ hr (hcRight_bounds hc hr small hb)
    | down =>
      have hd := hcDownSupported s t c ch
      have hy : hcRead s t (hcDown c) = some (t (hcDown c)) := if_pos hd
      have small := hcForward_down_le _ _ _ (hy ▸ ch)
      simp only [hcForwardWalk, ch]
      exact ih _ _ hd (hcDown_bounds hc hd small hb)

theorem hcColumnOrder_mem {s : Finset Cell} {c : Cell} :
    c ∈ hcColumnOrder s ↔ c ∈ s := by
  rcases c with ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨col, _, row⟩ := List.mem_flatMap.mp h
    obtain ⟨r, enrolled, pair⟩ := List.mem_map.mp row
    have atCell : (r,col) ∈ s := of_decide_eq_true (List.mem_filter.mp enrolled).2
    exact pair ▸ atCell
  · intro h
    have hi : i ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) h
    have hj : j ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    apply List.mem_map.mpr
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true h⟩, rfl⟩

/-- Both classes of true interval bounds survive the entire forward scan. -/
theorem hcForward_admissible (shape : YoungDiagram) (k : ℕ) (content : HCGrid)
    (hb : HCContentAdmissible shape.cells k content) :
    HCContentAdmissible shape.cells k (hcForward shape.cells content).1 ∧
      HCHookAdmissible shape (hcForward shape.cells content).2 := by
  have fold (cells : List Cell) (included : ∀ c ∈ cells, c ∈ shape.cells)
      (t h : HCGrid) (ht : HCContentAdmissible shape.cells k t)
      (hh : HCHookAdmissible shape h) :
      let out := cells.foldl (hcInsert shape.cells) (t,h)
      HCContentAdmissible shape.cells k out.1 ∧ HCHookAdmissible shape out.2 := by
    induction cells generalizing t h with
    | nil => exact ⟨ht,hh⟩
    | cons a tail ih =>
      have ha := included a (by simp)
      apply ih (fun c hc => included c (by simp [hc]))
      · exact hcWalk_content_admissible shape.cells k (hcFuel shape.cells) t a ha ht
      · exact hcInsert_hook_admissible shape t h a ha hh
  exact fold _ (fun _ hc => hcColumnOrder_mem.mp (List.mem_reverse.mp hc)) _ _ hb
    (hcZero_admissible shape)

end TableauFleet
