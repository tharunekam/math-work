import HookContentBounds

/-!
# The local order invariant for bounded hook–content slides

Subtracting the row index from each integer entry turns weak rows and strict
columns into two weak inequalities. The hole is the sole vertex whose
outgoing edges may violate weak increase. At its incoming vertices the
replaced value must lie above every predecessor.
-/

namespace TableauFleet

def hcNormal (t : HCGrid) (c : Cell) : ℤ := t c - (c.1 : ℤ)

def hcEdge (a b : Cell) : Prop := b = hcRight a ∨ b = hcDown a

theorem hcEdge_ne {a b : Cell} (h : hcEdge a b) : a ≠ b := by
  rcases h with rfl | rfl
  · exact hc_ne_right _
  · exact hc_ne_down _

def HCOrderedExcept (active : Set Cell) (u : HCGrid) (hole : Cell) : Prop :=
  ∀ a ∈ active, ∀ b ∈ active, hcEdge a b → a ≠ hole → u a ≤ u b

def HCPredecessorBound (active : Set Cell) (u : HCGrid) (hole : Cell) : Prop :=
  ∀ a ∈ active, hcEdge a hole →
    (hcRight hole ∈ active → u a ≤ u (hcRight hole) + 1) ∧
    (hcDown hole ∈ active → u a ≤ u (hcDown hole))

def hcReplacePair (u : HCGrid) (a b : Cell) (x y : ℤ) (c : Cell) : ℤ :=
  if c = a then x else if c = b then y else u c

/-- All edges other than those leaving the new hole remain ordered after a
two-cell replacement satisfying the local comparison tests. -/
theorem hcOrdered_move {active : Set Cell} {u : HCGrid} {a b : Cell}
    (hne : a ≠ b) (hb : b ∈ active) (old : HCOrderedExcept active u a)
    (fill special : ℤ) (hfs : fill ≤ special) (hbs : u b ≤ special)
    (incoming : ∀ p ∈ active, hcEdge p a → u p ≤ fill)
    (outgoing : ∀ q ∈ active, hcEdge a q → q ≠ b → fill ≤ u q) :
    HCOrderedExcept active (hcReplacePair u a b fill special) b := by
  intro p hp q hq edge pn
  by_cases pa : p = a
  · subst p
    by_cases qb : q = b
    · subst q
      simpa [hcReplacePair, hne, Ne.symm hne] using hfs
    · have qa : q ≠ a := Ne.symm (hcEdge_ne edge)
      simpa [hcReplacePair, qa, qb] using outgoing q hq edge qb
  by_cases qa : q = a
  · subst q
    simpa [hcReplacePair, pa, pn] using incoming p hp edge
  by_cases qb : q = b
  · subst q
    have pBelow := old p hp b hb edge pa
    simpa [hcReplacePair, pa, pn, Ne.symm hne] using pBelow.trans hbs
  · simpa [hcReplacePair, pa, pn, qa, qb] using old p hp q hq edge pa

/-- The two upcoming comparison bounds depend only on the last inserted
value and the two successors of the new hole. -/
theorem hcPredecessor_move {active : Set Cell} {u : HCGrid} {a b : Cell}
    (step : hcEdge a b) (hb : b ∈ active) (old : HCOrderedExcept active u a)
    (fill special : ℤ) (hbf : u b ≤ fill)
    (hr : hcRight b ∈ active → fill ≤ u (hcRight b) + 1)
    (hd : hcDown b ∈ active → fill ≤ u (hcDown b)) :
    HCPredecessorBound active (hcReplacePair u a b fill special) b := by
  have rankStep : hcRank a + 1 = hcRank b := by
    rcases step with rfl | rfl <;> simp [hcRank, hcRight, hcDown] <;> omega
  have ra : hcRight b ≠ a := by
    intro h
    have := congrArg hcRank h
    simp [hcRank, hcRight] at *
    omega
  have da : hcDown b ≠ a := by
    intro h
    have := congrArg hcRank h
    simp [hcRank, hcDown] at *
    omega
  have rb := Ne.symm (hc_ne_right b)
  have db := Ne.symm (hc_ne_down b)
  intro p hp edge
  have pb := hcEdge_ne edge
  have hpBound : hcReplacePair u a b fill special p ≤ fill := by
    by_cases pa : p = a
    · simp [hcReplacePair, pa]
    · simpa [hcReplacePair, pa, pb] using (old p hp b hb edge pa).trans hbf
  constructor
  · intro hr'
    simpa [hcReplacePair, ra, rb] using hpBound.trans (hr hr')
  · intro hd'
    simpa [hcReplacePair, da, db] using hpBound.trans (hd hd')

theorem hcRight_normal (t : HCGrid) (a : Cell) :
    hcNormal (hcSlideEdge a (hcRight a) (hc_ne_right a) 1 t) =
      hcReplacePair (hcNormal t) a (hcRight a) (hcNormal t (hcRight a) + 1) (hcNormal t a) := by
  funext c
  by_cases ha : c = a
  · subst c
    simp [hcNormal, hcSlideEdge, hcReplacePair, hcRight]
    <;> omega
  by_cases hb : c = hcRight a
  · subst c
    have ne : (a.1,a.2+1) ≠ a := ha
    simp [hcNormal, hcSlideEdge, hcReplacePair, ne, hcRight]
  · simp [hcNormal, hcSlideEdge, hcReplacePair, ha, hb]

theorem hcDown_normal (t : HCGrid) (a : Cell) :
    hcNormal (hcSlideEdge a (hcDown a) (hc_ne_down a) (-1) t) =
      hcReplacePair (hcNormal t) a (hcDown a) (hcNormal t (hcDown a)) (hcNormal t a - 1) := by
  funext c
  by_cases ha : c = a
  · subst c
    simp [hcNormal, hcSlideEdge, hcReplacePair, hcDown]
    <;> omega
  by_cases hb : c = hcDown a
  · subst c
    have ne : (a.1+1,a.2) ≠ a := ha
    simp [hcNormal, hcSlideEdge, hcReplacePair, ne, hcDown]
    <;> omega
  · simp [hcNormal, hcSlideEdge, hcReplacePair, ha, hb]

end TableauFleet
