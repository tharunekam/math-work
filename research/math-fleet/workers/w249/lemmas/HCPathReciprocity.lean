import HCSlideHistory

namespace TableauFleet

/-- The active region contains the column-major suffix beginning at the
pivot. In particular, it contains the competing predecessor at each bend. -/
def HCSuffixCovered (s : Finset Cell) (active : Set Cell) (p : Cell) : Prop :=
  ∀ c ∈ s, p.2 < c.2 ∨ p.2 = c.2 ∧ p.1 ≤ c.1 → c ∈ active

theorem hcBackDir_after_right {s : Finset Cell} {active : Set Cell} {p a : Cell}
    (t : HCGrid) (covered : HCSuffixCovered s active p)
    (ord : HCOrderedExcept active (hcNormal t) a) (ha : a ∈ s)
    (hb : hcRight a ∈ active) (col : p.2 ≤ a.2) :
    hcBackDir s (hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t) p (hcRight a) = .right := by
  let z : Cell := (a.1-1,a.2+1)
  have hcol : p.2 < (hcRight a).2 := by change p.2 < a.2 + 1; omega
  have hleft : ((hcRight a).1,(hcRight a).2 - 1) = a := by simp [hcRight]
  have hleftval : hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t a = t (hcRight a) + 1 := by
    simp [hcSlideEdge]
  by_cases row : 0 < a.1
  · have hrow : 0 < (hcRight a).1 := row
    have he : ((hcRight a).1 - 1,(hcRight a).2) = z := rfl
    by_cases hz : z ∈ s
    · have za : z ≠ a := by
        intro h
        have := congrArg Prod.snd h
        change a.2+1 = a.2 at this
        omega
      have zb : z ≠ hcRight a := by
        intro h
        have := congrArg Prod.fst h
        change a.1-1 = a.1 at this
        omega
      have edge : hcRight a = hcDown z := by
        apply Prod.ext
        · change a.1 = a.1-1+1; omega
        · rfl
      have hzA := covered z hz (Or.inl hcol)
      have hu := ord z hzA (hcRight a) hb (Or.inr edge) za
      change t z - ((a.1-1 : ℕ) : ℤ) ≤ t (hcRight a) - (a.1 : ℤ) at hu
      have ht : t z < t (hcRight a) := by omega
      simp [hcBackDir, hcol, hrow, hleft, he, hcRead, ha, hz, hleftval,
        hcSlideEdge, za, zb, hcBackwardChoice, ht, hcut]
    · simp [hcBackDir, hcol, hrow, hleft, he, hcRead, ha, hz, hcBackwardChoice]
  · have hrow : ¬ 0 < (hcRight a).1 := row
    simp [hcBackDir, hcol, hrow, hleft, hcRead, ha, hcBackwardChoice]

theorem hcBackDir_after_down {s : Finset Cell} {active : Set Cell} {p a : Cell}
    (t : HCGrid) (covered : HCSuffixCovered s active p)
    (ord : HCOrderedExcept active (hcNormal t) a) (ha : a ∈ s)
    (hb : hcDown a ∈ active) (row : p.1 ≤ a.1) :
    hcBackDir s (hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t) p (hcDown a) = .down := by
  let z : Cell := (a.1+1,a.2-1)
  have hrow : 0 < (hcDown a).1 := Nat.zero_lt_succ _
  have hup : ((hcDown a).1 - 1,(hcDown a).2) = a := by simp [hcDown]
  have zleft : ((hcDown a).1,(hcDown a).2-1) = z := rfl
  by_cases col : p.2 < (hcDown a).2
  · have pc : p.2 < a.2 := col
    by_cases hz : z ∈ s
    · have za : z ≠ a := by
        intro h
        have := congrArg Prod.fst h
        change a.1+1 = a.1 at this
        omega
      have zb : z ≠ hcDown a := by
        intro h
        have := congrArg Prod.snd h
        change a.2-1 = a.2 at this
        omega
      have edge : hcDown a = hcRight z := by
        apply Prod.ext
        · rfl
        · change a.2 = a.2-1+1; omega
      have hpos : p.2 < z.2 ∨ p.2 = z.2 ∧ p.1 ≤ z.1 := by
        dsimp [z]; omega
      have hu := ord z (covered z hz hpos) (hcDown a) hb (Or.inl edge) za
      change t z - ((a.1+1 : ℕ) : ℤ) ≤ t (hcDown a) - ((a.1+1 : ℕ) : ℤ) at hu
      have ht : t z ≤ t (hcDown a) := by omega
      have hcut : ¬ t z - 1 > t (hcDown a) + (-1) := by omega
      simp [hcBackDir, col, hrow, hup, zleft, hcRead, ha, hz,
        hcSlideEdge, za, zb, hcBackwardChoice, ht]
    · simp [hcBackDir, col, hrow, hup, zleft, hcRead, ha, hz, hcBackwardChoice]
  · simp [hcBackDir, col, hrow, hup, hcRead, ha, hcBackwardChoice]

/-- A concrete forward walk, observed after any number of moves, has a
reverse path on its resulting tableau. Undoing that actual path restores
the exact initial grid on every cell. -/
theorem hcForwardWalk_history {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (p : Cell) (covered : HCSuffixCovered s active p)
    (fuel : ℕ) (initial t : HCGrid) (a : Cell) (xs : List Cell)
    (history : HCSlideHistory s p initial t a xs) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    ∃ ys, HCSlideHistory s p initial (hcForwardWalk s fuel t a).1 (hcForwardWalk s fuel t a).2 ys := by
  induction fuel generalizing a t xs with
  | zero => exact ⟨xs,history⟩
  | succ fuel ih =>
    have bounds := history.trace.pivot_le
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop => exact ⟨xs,by simpa only [hcForwardWalk,ch] using history⟩
    | right =>
      have hb := R.next a ha _ (hcRightSupported s t a ch) (Or.inl rfl)
      have e : hcEdge a (hcRight a) := Or.inl rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcRight] using hcBackDir_after_right t covered ord (R.subset a ha) hb bounds.2)
      obtain ⟨hord,hpred⟩ := hcAdvance_right R t a ha ord pred ch
      simp only [hcForwardWalk,ch]
      exact ih _ _ _ (by simpa [hcStepSign,hcRight] using hst) hb hord hpred
    | down =>
      have hb := R.next a ha _ (hcDownSupported s t a ch) (Or.inr rfl)
      have e : hcEdge a (hcDown a) := Or.inr rfl
      have hst := hcSlideHistory_step history e
        (by simpa [hcStepSign,hcDown] using hcBackDir_after_down t covered ord (R.subset a ha) hb bounds.1)
      obtain ⟨hord,hpred⟩ := hcAdvance_down R t a ha ord pred ch
      simp only [hcForwardWalk,ch]
      exact ih _ _ _ (by simpa [hcStepSign,hcDown] using hst) hb hord hpred

theorem hcForwardWalk_reciprocal {shape : YoungDiagram} {active : Set Cell}
    (R : HCActiveRegion shape.cells active) (p : Cell) (covered : HCSuffixCovered shape.cells active p)
    (t : HCGrid) (hp : p ∈ active) (ord : HCOrderedExcept active (hcNormal t) p)
    (pred : HCPredecessorBound active (hcNormal t) p) :
    let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
    ∃ path, HCBackTrace p out.2 path ∧
      hcBackPath shape.cells out.1 p (shape.cells.card + 1) out.2 = some path ∧
      hcUndoPath path out.1 = t := by
  let out := hcForwardWalk shape.cells (hcFuel shape.cells) t p
  obtain ⟨path,h⟩ := hcForwardWalk_history R p covered _ t t p [p]
    (hcSlideHistory_start _ _ _) hp ord pred
  obtain ⟨hend,_,_⟩ := hcWalk_order_except R (hcFuel shape.cells) t p hp ord pred
  have room := hcRank_succ_le_card (μ := shape) (R.subset _ hend)
  exact ⟨path,h.trace,h.readback out.1 (fun _ _ => rfl) _ (by omega),h.undo⟩

end TableauFleet
