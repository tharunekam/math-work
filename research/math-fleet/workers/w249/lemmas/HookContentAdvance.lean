import HookContentOrder

/-! # The two directional steps of a forward slide preserve the hole invariant -/

namespace TableauFleet

structure HCActiveRegion (s : Finset Cell) (active : Set Cell) : Prop where
  subset : ∀ c ∈ active, c ∈ s
  next : ∀ a ∈ active, ∀ b ∈ s, hcEdge a b → b ∈ active
  southwest : ∀ a, hcDown (hcRight a) ∈ s → hcDown a ∈ s

private theorem hcRightCompare (v x y : ℤ)
    (h : hcForwardChoice v (some x) (some y) = .right) : x + 1 < y := by
  by_contra bad
  by_cases stop : v ≤ x ∧ v < y <;> simp [hcForwardChoice, stop, bad] at h

private theorem hcDownCompare (v x y : ℤ)
    (h : hcForwardChoice v (some x) (some y) = .down) : y ≤ x + 1 := by
  by_contra! bad
  by_cases stop : v ≤ x ∧ v < y <;> simp [hcForwardChoice, stop, bad] at h

theorem hcAdvance_right {s : Finset Cell} {active : Set Cell} (R : HCActiveRegion s active)
    (t : HCGrid) (a : Cell) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a)
    (ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) = .right) :
    let v := hcNormal (hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t)
    HCOrderedExcept active v (hcRight a) ∧ HCPredecessorBound active v (hcRight a) := by
  have hr := hcRightSupported s t a ch
  have ar := R.next a ha _ hr (Or.inl rfl)
  have readR : hcRead s t (hcRight a) = some (t (hcRight a)) := if_pos hr
  have orderX := hcForward_right_lt (t a) (t (hcRight a)) (hcRead s t (hcDown a)) (readR ▸ ch)
  have hfs : hcNormal t (hcRight a) + 1 ≤ hcNormal t a := by
    change t (hcRight a) - (a.1 : ℤ) + 1 ≤ t a - (a.1 : ℤ)
    omega
  have other (hd : hcDown a ∈ active) : hcNormal t (hcRight a) + 1 ≤ hcNormal t (hcDown a) := by
    have readD : hcRead s t (hcDown a) = some (t (hcDown a)) := if_pos (R.subset _ hd)
    have compare := hcRightCompare _ _ _ (readD ▸ readR ▸ ch)
    change t (hcRight a) - (a.1 : ℤ) + 1 ≤ t (hcDown a) - ((a.1 + 1 : ℕ) : ℤ)
    omega
  dsimp only
  rw [hcRight_normal]
  constructor
  · apply hcOrdered_move (hc_ne_right a) ar ord _ _ hfs (by omega)
    · intro p hp edge
      exact (pred p hp edge).1 ar
    · intro q hq edge neq
      rcases edge with he | he
      · exact False.elim (neq he)
      · subst q; exact other hq
  · apply hcPredecessor_move (Or.inl rfl) ar ord _ _ (by omega)
    · intro hh
      have o := ord _ ar _ hh (Or.inl rfl) (hc_ne_right a).symm
      omega
    · intro hh
      have downS := R.southwest a (R.subset _ hh)
      have downA := R.next a ha _ downS (Or.inr rfl)
      have side := ord (hcDown a) downA (hcDown (hcRight a)) hh
        (Or.inl rfl) (hc_ne_down a).symm
      exact (other downA).trans side

theorem hcAdvance_down {s : Finset Cell} {active : Set Cell} (R : HCActiveRegion s active)
    (t : HCGrid) (a : Cell) (ha : a ∈ active)
    (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a)
    (ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) = .down) :
    let v := hcNormal (hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t)
    HCOrderedExcept active v (hcDown a) ∧ HCPredecessorBound active v (hcDown a) := by
  have hd := hcDownSupported s t a ch
  have ad := R.next a ha _ hd (Or.inr rfl)
  have readD : hcRead s t (hcDown a) = some (t (hcDown a)) := if_pos hd
  have orderY := hcForward_down_le (t a) (t (hcDown a)) (hcRead s t (hcRight a)) (readD ▸ ch)
  have hfs : hcNormal t (hcDown a) ≤ hcNormal t a - 1 := by
    change t (hcDown a) - ((a.1 + 1 : ℕ) : ℤ) ≤ t a - (a.1 : ℤ) - 1
    omega
  have other (hr : hcRight a ∈ active) : hcNormal t (hcDown a) ≤ hcNormal t (hcRight a) := by
    have readR : hcRead s t (hcRight a) = some (t (hcRight a)) := if_pos (R.subset _ hr)
    have compare := hcDownCompare _ _ _ (readR ▸ readD ▸ ch)
    change t (hcDown a) - ((a.1+1 : ℕ) : ℤ) ≤ t (hcRight a) - (a.1 : ℤ)
    omega
  dsimp only
  rw [hcDown_normal]
  constructor
  · apply hcOrdered_move (hc_ne_down a) ad ord _ _ hfs hfs
    · intro p hp edge; exact (pred p hp edge).2 ad
    · intro q hq edge neq
      rcases edge with he | he
      · subst q; exact other hq
      · exact False.elim (neq he)
  · apply hcPredecessor_move (Or.inr rfl) ad ord _ _ (le_refl _)
    · intro hh
      have o := ord _ ad _ hh (Or.inl rfl) (hc_ne_down a).symm
      omega
    · intro hh
      exact ord _ ad _ hh (Or.inr rfl) (hc_ne_down a).symm

end TableauFleet
