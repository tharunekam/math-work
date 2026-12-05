import HCPathReciprocity

namespace TableauFleet

/-- Rightward replay of an undone left step. The other possible successor
can only compete through a strict column inequality of the old tableau. -/
theorem hcForward_after_undo_right {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (t : HCGrid) (b : Cell)
    (hb : b ∈ active) (ha : hcRight b ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) (hcRight b)) :
    let u := hcUndoEdge (hcRight b) b t
    hcForwardChoice (u b) (hcRead s u (hcRight b)) (hcRead s u (hcDown b)) = .right := by
  let a := hcRight b
  let d := hcDown b
  have hba := hc_ne_right b
  have hdb : d ≠ b := (hc_ne_down b).symm
  have hda : d ≠ a := by
    intro h
    have := congrArg Prod.fst h
    change b.1+1 = b.1 at this
    omega
  have hrow := ord b hb a ha (Or.inl rfl) hba
  change t b - (b.1 : ℤ) ≤ t a - (b.1 : ℤ) at hrow
  have noStop : ¬ t a ≤ t b - 1 := by omega
  have ub : hcUndoEdge a b t b = t a := by simp [hcUndoEdge]
  have ua : hcUndoEdge a b t a = t b - 1 := by simp [hcUndoEdge, a, hcRight]
  have ud : hcUndoEdge a b t d = t d := by simp [hcUndoEdge,hdb,hda]
  change hcForwardChoice (hcUndoEdge a b t b) (hcRead s (hcUndoEdge a b t) a)
    (hcRead s (hcUndoEdge a b t) d) = .right
  by_cases hd : d ∈ s
  · have hdA := R.next b hb d hd (Or.inr rfl)
    have hcol := ord b hb d hdA (Or.inr rfl) hba
    change t b - (b.1 : ℤ) ≤ t d - ((b.1+1 : ℕ) : ℤ) at hcol
    have choose : t b - 1 + 1 < t d := by omega
    simp only [hcRead, if_pos (R.subset a ha), if_pos hd, ub, ua, ud, hcForwardChoice,
      noStop, false_and, if_false, if_pos choose]
  · simp [hcRead, R.subset a ha, hd, ub, ua, hcForwardChoice, noStop]

theorem hcForward_after_undo_down {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (t : HCGrid) (b : Cell)
    (hb : b ∈ active) (ha : hcDown b ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) (hcDown b)) :
    let u := hcUndoEdge (hcDown b) b t
    hcForwardChoice (u b) (hcRead s u (hcRight b)) (hcRead s u (hcDown b)) = .down := by
  let a := hcDown b
  let r := hcRight b
  have hba := hc_ne_down b
  have hrb : r ≠ b := (hc_ne_right b).symm
  have hra : r ≠ a := by
    intro h
    have := congrArg Prod.fst h
    change b.1 = b.1+1 at this
    omega
  have hcol := ord b hb a ha (Or.inr rfl) hba
  change t b - (b.1 : ℤ) ≤ t a - ((b.1+1 : ℕ) : ℤ) at hcol
  have noStop : ¬ t a < t b + 1 := by omega
  have ub : hcUndoEdge a b t b = t a := by simp [hcUndoEdge]
  have ua : hcUndoEdge a b t a = t b + 1 := by simp [hcUndoEdge, a, hcDown]
  have ur : hcUndoEdge a b t r = t r := by simp [hcUndoEdge,hrb,hra]
  change hcForwardChoice (hcUndoEdge a b t b) (hcRead s (hcUndoEdge a b t) r)
    (hcRead s (hcUndoEdge a b t) a) = .down
  by_cases hr : r ∈ s
  · have hrA := R.next b hb r hr (Or.inl rfl)
    have hrow := ord b hb r hrA (Or.inl rfl) hba
    change t b - (b.1 : ℤ) ≤ t r - (b.1 : ℤ) at hrow
    have choose : ¬ t r + 1 < t b + 1 := by omega
    simp only [hcRead, if_pos (R.subset a ha), if_pos hr, ub, ua, ur, hcForwardChoice,
      noStop, and_false, if_false, if_neg choose]
  · simp [hcRead, R.subset a ha, hr, ub, ua, hcForwardChoice, noStop]

theorem hcApplyEdge_undo {a b : Cell} (hne : a ≠ b) (t : HCGrid) :
    hcSlideEdge a b hne (hcStepSign a b) (hcUndoEdge b a t) = t :=
  (hcSlideEdge a b hne (hcStepSign a b)).apply_symm_apply t

/-- Defect bound through the reverse-moving hole. Moving its west
predecessor right subtracts a unit in normalized coordinates. -/
def HCReverseBridge (A : Set Cell) (u : HCGrid) (a : Cell) : Prop :=
  ∀ b ∈ A, hcEdge b a → ∀ q ∈ A, hcEdge a q →
    u b - (if b.1 = a.1 then 1 else 0) ≤ u q

theorem hcOrdered_reverseBridge (A : Set Cell) (u : HCGrid) (a : Cell) (ha : a ∈ A)
    (h : HCOrdered A u) : HCReverseBridge A u a := by
  intro b hb ba q hq aq
  have h1 := h b hb a ha ba
  have h2 := h a ha q hq aq
  split <;> omega

end TableauFleet
