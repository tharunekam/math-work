import RankLifts
import HookContentTrace
import HookContentBounds

namespace TableauFleet

/-- Change only the off-diagram values of a grid. -/
def gridPad (s : Finset Cell) (outside t : HCGrid) (c : Cell) : ℤ :=
  if c ∈ s then t c else outside c

theorem hcRead_gridPad (s : Finset Cell) (outside t : HCGrid) (c : Cell) :
    hcRead s (gridPad s outside t) c = hcRead s t c := by
  by_cases hc : c ∈ s <;> simp [hcRead, gridPad, hc]

theorem hcSlideEdge_gridPad (s : Finset Cell) (outside t : HCGrid) (a b : Cell)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (d : ℤ) :
    hcSlideEdge a b hab d (gridPad s outside t) = gridPad s outside (hcSlideEdge a b hab d t) := by
  funext i
  by_cases hi : i ∈ s
  · simp [gridPad, hcSlideEdge, hi, ha, hb]
  · have hia : i ≠ a := fun he => hi (he ▸ ha)
    have hib : i ≠ b := fun he => hi (he ▸ hb)
    simp [gridPad, hcSlideEdge, hi, hia, hib]

theorem forwardChoice_right_mem (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .right) :
    hcRight c ∈ s := by
  by_contra hn
  rw [show hcRead s t (hcRight c) = none by simp [hcRead, hn]] at h
  cases v : hcRead s t (hcDown c) with
  | none => simp [v, hcForwardChoice] at h
  | some y => by_cases hh : t c < y <;> simp [v, hcForwardChoice, hh] at h

theorem forwardChoice_down_mem (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .down) :
    hcDown c ∈ s := by
  by_contra hn
  rw [show hcRead s t (hcDown c) = none by simp [hcRead, hn]] at h
  cases v : hcRead s t (hcRight c) with
  | none => simp [v, hcForwardChoice] at h
  | some y => by_cases hh : t c ≤ y <;> simp [v, hcForwardChoice, hh] at h

theorem hcForwardWalk_gridPad (s : Finset Cell) (outside : HCGrid) (fuel : ℕ)
    (t : HCGrid) (c : Cell) (hc : c ∈ s) :
    hcForwardWalk s fuel (gridPad s outside t) c =
      ((gridPad s outside (hcForwardWalk s fuel t c).1), (hcForwardWalk s fuel t c).2) := by
  induction fuel generalizing t c with
  | zero => rfl
  | succ fuel ih =>
    rw [hcForwardWalk, hcForwardWalk]
    simp only [hcRead_gridPad, show gridPad s outside t c = t c by simp [gridPad, hc]]
    cases h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => rfl
    | right =>
      have hr := forwardChoice_right_mem s t c h
      rw [hcSlideEdge_gridPad s outside t c (hcRight c) hc hr (hc_ne_right c) 1]
      exact ih _ _ hr
    | down =>
      have hd := forwardChoice_down_mem s t c h
      rw [hcSlideEdge_gridPad s outside t c (hcDown c) hc hd (hc_ne_down c) (-1)]
      exact ih _ _ hd

def gridPadState (s : Finset Cell) (outside : HCGrid) (state : HCGrid × HCGrid) :=
  (gridPad s outside state.1, state.2)

theorem hcInsert_gridPad (s : Finset Cell) (outside : HCGrid) (st : HCGrid × HCGrid)
    (pivot : Cell) (hp : pivot ∈ s) :
    hcInsert s (gridPadState s outside st) pivot = gridPadState s outside (hcInsert s st pivot) := by
  unfold gridPadState hcInsert
  dsimp only
  rw [hcForwardWalk_gridPad s outside (hcFuel s) st.1 pivot hp]
  cases hcForwardWalk s (hcFuel s) st.1 pivot
  rfl

theorem hcInsert_fold_gridPad (s : Finset Cell) (outside : HCGrid)
    (pivots : List Cell) (hp : ∀ c ∈ pivots, c ∈ s) (st : HCGrid × HCGrid) :
    pivots.foldl (hcInsert s) (gridPadState s outside st) =
      gridPadState s outside (pivots.foldl (hcInsert s) st) := by
  induction pivots generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, hcInsert_gridPad s outside st p (hp p (by simp))]
    exact ih (fun i hi => hp i (by simp [hi])) _

theorem hcForward_gridPad (s : Finset Cell) (outside t : HCGrid) :
    hcForward s (gridPad s outside t) = gridPadState s outside (hcForward s t) := by
  apply hcInsert_fold_gridPad s outside (hcColumnOrder s).reverse _ (t, fun _ => 0)
  intro c hc
  exact hcColumnOrder_mem.mp (List.mem_reverse.mp hc)

end TableauFleet
