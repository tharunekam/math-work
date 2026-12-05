import HCReverseReplay
import HCBackReads

namespace TableauFleet

theorem hcEdge_rank {a b : Cell} (h : hcEdge a b) : hcRank b = hcRank a + 1 :=
  hcGridEdge_rank h

theorem hcReverse_order_move {A : Set Cell} {u : HCGrid} {a b : Cell}
    (edge : hcEdge b a) (hb : b ∈ A) (ord : HCOrderedExcept A u a)
    (fill marker : ℤ) (large : u b ≤ marker)
    (incoming : ∀ x ∈ A, hcEdge x a → x ≠ b → u x ≤ fill)
    (outgoing : ∀ q ∈ A, hcEdge a q → fill ≤ u q) :
    HCOrderedExcept A (hcReplacePair u a b fill marker) b := by
  have rk := hcEdge_rank edge
  intro x hx y hy xy xb
  have step := hcEdge_rank xy
  by_cases xa : x = a
  · subst x
    have ya : y ≠ a := (hcEdge_ne xy).symm
    have yb : y ≠ b := fun he => by subst y; omega
    simp [hcReplacePair,ya,yb,outgoing y hy xy]
  by_cases ya : y = a
  · subst y
    simpa [hcReplacePair,xa,xb] using incoming x hx xy xb
  by_cases yb : y = b
  · subst y
    simpa [hcReplacePair,xa,xb,ya] using (ord x hx b hb xy xa).trans large
  · simpa [hcReplacePair,xa,xb,ya,yb] using ord x hx y hy xy xa

theorem hcReverse_bridge_move {A : Set Cell} {u : HCGrid} {a b : Cell}
    (edge : hcEdge b a) (hb : b ∈ A) (ord : HCOrderedExcept A u a)
    (fill marker : ℤ)
    (tight : ∀ x ∈ A, hcEdge x b → u x - (if x.1 = b.1 then 1 else 0) ≤ fill) :
    HCReverseBridge A (hcReplacePair u a b fill marker) b := by
  intro x hx xb q hq bq
  have rk := hcEdge_rank edge
  have rx := hcEdge_rank xb
  have rq := hcEdge_rank bq
  have xa : x ≠ a := fun he => by subst x; omega
  have xne := hcEdge_ne xb
  have qb := (hcEdge_ne bq).symm
  by_cases qa : q = a
  · subst q
    simpa [hcReplacePair,xa,xne] using tight x hx xb
  · have first := ord x hx b hb xb xa
    have last := ord b hb q hq bq (hcEdge_ne edge)
    simp only [hcReplacePair,if_neg xa,if_neg xne,if_neg qa,if_neg qb]
    split <;> omega

theorem hcUndoRight_normal (t : HCGrid) (b : Cell) :
    hcNormal (hcUndoEdge (hcRight b) b t) = hcReplacePair (hcNormal t)
      (hcRight b) b (hcNormal t b - 1) (hcNormal t (hcRight b)) := by
  funext z
  by_cases za : z = hcRight b
  · subst z
    simp only [hcNormal, hcUndoRight_value, hcReplacePair, if_pos rfl]
    change t b - 1 - (b.1 : ℤ) = t b - (b.1 : ℤ) - 1
    omega
  by_cases zb : z = b
  · subst z
    simp only [hcNormal, hcUndoEdge, hcReplacePair, if_pos rfl, if_neg (hc_ne_right b)]
  · simp [hcNormal,hcUndoEdge,hcReplacePair,za,zb]

theorem hcUndoDown_normal (t : HCGrid) (b : Cell) :
    hcNormal (hcUndoEdge (hcDown b) b t) = hcReplacePair (hcNormal t)
      (hcDown b) b (hcNormal t b) (hcNormal t (hcDown b) + 1) := by
  funext z
  by_cases za : z = hcDown b
  · subst z
    simp only [hcNormal, hcUndoDown_value, hcReplacePair, if_pos rfl]
    change t b + 1 - ((b.1+1 : ℕ) : ℤ) = t b - (b.1 : ℤ)
    omega
  by_cases zb : z = b
  · subst z
    simp only [hcNormal, hcUndoEdge, hcReplacePair, if_pos rfl, if_neg (hc_ne_down b)]
    change t (hcDown b) - (b.1 : ℤ) = t (hcDown b) - ((b.1+1 : ℕ) : ℤ) + 1
    omega
  · simp [hcNormal,hcUndoEdge,hcReplacePair,za,zb]

end TableauFleet
