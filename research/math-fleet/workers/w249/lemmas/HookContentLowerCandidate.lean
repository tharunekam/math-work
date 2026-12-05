import HookContentShiftedCandidate

/-! # An unchanged old mark cannot enter above and to the right of the forward endpoint -/

namespace TableauFleet

theorem hcWalk_unchanged_beyond (s : Finset Cell) (fuel : ℕ) (t : HCGrid) (a z : Cell)
    (ha : a ∈ s)
    (beyond : (hcForwardWalk s fuel t a).2.1 < z.1 ∨ (hcForwardWalk s fuel t a).2.2 < z.2) :
    (hcForwardWalk s fuel t a).1 z = t z := by
  induction fuel generalizing t a with
  | zero => rfl
  | succ n ih =>
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop => simp only [hcForwardWalk,ch]
    | right =>
      have hr := hcRightSupported s t a ch
      let step := hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t
      have endBounds := hcWalk_preserves s n step (hcRight a) hr
      simp only [hcForwardWalk,ch] at beyond ⊢
      have ys : (hcRight a).1 ≤ (hcForwardWalk s n step (hcRight a)).2.1 := endBounds.2.1
      have xs : (hcRight a).2 ≤ (hcForwardWalk s n step (hcRight a)).2.2 := endBounds.2.2.1
      have away : (hcRight a).1 < z.1 ∨ (hcRight a).2 < z.2 := by
        change _ ∨ _ at beyond
        rcases beyond with h|h
        · exact Or.inl (ys.trans_lt h)
        · exact Or.inr (xs.trans_lt h)
      have na : z ≠ a := by intro eq; subst z; simp [hcRight] at away
      have nb : z ≠ hcRight a := by intro eq; subst z; simp at away
      have restore := ih step (hcRight a) hr beyond
      simpa [step,hcSlideEdge,na,nb] using restore
    | down =>
      have hd := hcDownSupported s t a ch
      let step := hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t
      have endBounds := hcWalk_preserves s n step (hcDown a) hd
      simp only [hcForwardWalk,ch] at beyond ⊢
      have ys : (hcDown a).1 ≤ (hcForwardWalk s n step (hcDown a)).2.1 := endBounds.2.1
      have xs : (hcDown a).2 ≤ (hcForwardWalk s n step (hcDown a)).2.2 := endBounds.2.2.1
      have away : (hcDown a).1 < z.1 ∨ (hcDown a).2 < z.2 := by
        rcases beyond with h|h
        · exact Or.inl (ys.trans_lt h)
        · exact Or.inr (xs.trans_lt h)
      have na : z ≠ a := by intro eq; subst z; simp [hcDown] at away
      have nb : z ≠ hcDown a := by intro eq; subst z; simp at away
      have restore := ih step (hcDown a) hd beyond
      simpa [step,hcSlideEdge,na,nb] using restore

theorem hcRowEastOfWest {p a : Cell} {xs : List Cell} {i j : ℕ}
    (tr : HCBackTrace p a xs) (edge : HCWestIn i j xs) (z : Cell) (hz : z ∈ xs)
    (east : j < z.2) : i ≤ z.1 := by
  induction edge generalizing p a z with
  | here rest =>
    cases tr with
    | @step _ b _ _ tail =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · obtain ⟨rs,eq⟩ := tail.head
        have eb : b = (i,j) := (List.cons.inj eq).1.symm
        have cols := (tail.le_start z hz).2
        rw [eb] at cols
        change z.2 ≤ j at cols
        omega
  | @later rest c edge ih =>
    cases tr with
    | done => cases edge
    | @step _ b _ edgeAB tail =>
      rcases List.mem_cons.mp hz with rfl | hz
      · have below := (tail.le_start _ edge.high_mem).1
        change i ≤ b.1 at below
        rcases edgeAB with rfl | rfl <;> simp [hcRight,hcDown] <;> omega
      · exact ih tail z hz east

/-- On the older path, all vertices strictly east of the new endpoint
remain strictly below that endpoint. -/
theorem hcOld_beyond (shape : YoungDiagram) (t : HCGrid) (oldP newP mark : Cell)
    (path : List Cell) (tr : HCComparedTrace shape.cells t oldP mark path)
    (support : ∀ z ∈ path, z ∈ shape.cells) (newMem : newP ∈ shape.cells)
    (step : newP.1+1 = oldP.1) (col : newP.2 = oldP.2) (fuel : ℕ) (z : Cell)
    (hz : z ∈ path) (east : (hcForwardWalk shape.cells fuel t newP).2.2 < z.2) :
    (hcForwardWalk shape.cells fuel t newP).2.1 < z.1 := by
  let last := (hcForwardWalk shape.cells fuel t newP).2
  have low := (hcWalk_preserves shape.cells fuel t newP newMem).2.2.1
  have high := (tr.trace.le_start z hz).2
  change newP.2 ≤ last.2 at low
  change last.2 < z.2 at east
  obtain ⟨i,west,_⟩ := (hcColumnFloor_cuts tr.trace).2.2 (last.2+1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at west
  have above := hcForward_strictly_above_old_west shape t oldP mark path tr
    support (by omega) newP step col newMem fuel i last.2 west rfl
  exact above.trans_le (hcRowEastOfWest tr.trace west z hz east)

theorem hcBackDir_southeast {s : Finset Cell} {t u : HCGrid} {oldP newP last z : Cell}
    (same : oldP.2 = newP.2) (below : last.1 < z.1) (east : last.2 < z.2)
    (unchanged : ∀ x, last.1 < x.1 ∨ last.2 < x.2 → u x = t x) :
    hcBackDir s u newP z = hcBackDir s t oldP z := by
  have west : u (z.1,z.2-1) = t (z.1,z.2-1) := unchanged _ (Or.inl below)
  have north : u (z.1-1,z.2) = t (z.1-1,z.2) := unchanged _ (Or.inr east)
  simp only [hcBackDir,hcRead,same,west,north]

end TableauFleet
