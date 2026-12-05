import HookContentAdvance

/-! # An HC insertion makes the whole active southeast region semistandard -/

namespace TableauFleet

def HCOrdered (active : Set Cell) (u : HCGrid) : Prop :=
  ∀ a ∈ active, ∀ b ∈ active, hcEdge a b → u a ≤ u b

theorem hcWalk_order_except {s : Finset Cell} {active : Set Cell}
    (R : HCActiveRegion s active) (fuel : ℕ) (t : HCGrid) (a : Cell)
    (ha : a ∈ active) (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    let out := hcForwardWalk s fuel t a
    out.2 ∈ active ∧ HCOrderedExcept active (hcNormal out.1) out.2 ∧
      HCPredecessorBound active (hcNormal out.1) out.2 := by
  induction fuel generalizing t a with
  | zero => exact ⟨ha, ord, pred⟩
  | succ n ih =>
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop =>
      simpa only [hcForwardWalk, ch] using
        (show a ∈ active ∧ HCOrderedExcept active (hcNormal t) a ∧
          HCPredecessorBound active (hcNormal t) a from ⟨ha, ord, pred⟩)
    | right =>
      have hs := hcRightSupported s t a ch
      obtain ⟨o,p⟩ := hcAdvance_right R t a ha ord pred ch
      simp only [hcForwardWalk, ch]
      exact ih _ _ (R.next a ha _ hs (Or.inl rfl)) o p
    | down =>
      have hs := hcDownSupported s t a ch
      obtain ⟨o,p⟩ := hcAdvance_down R t a ha ord pred ch
      simp only [hcForwardWalk, ch]
      exact ih _ _ (R.next a ha _ hs (Or.inr rfl)) o p

private theorem hcStop_right (v x : ℤ) (down : Option ℤ)
    (h : hcForwardChoice v (some x) down = .stop) : v ≤ x := by
  by_contra! bad
  cases down with
  | none => simp [hcForwardChoice, not_le.mpr bad] at h
  | some y =>
    by_cases pick : x + 1 < y <;> simp [hcForwardChoice, not_le.mpr bad, pick] at h

private theorem hcStop_down (v y : ℤ) (right : Option ℤ)
    (h : hcForwardChoice v right (some y) = .stop) : v < y := by
  by_contra! bad
  cases right with
  | none => simp [hcForwardChoice, not_lt.mpr bad] at h
  | some x =>
    by_cases pick : x + 1 < y <;> simp [hcForwardChoice, not_lt.mpr bad, pick] at h

theorem hcWalk_ordered {s : Finset Cell} {active : Set Cell} (R : HCActiveRegion s active)
    (t : HCGrid) (a : Cell) (ha : a ∈ active) (ord : HCOrderedExcept active (hcNormal t) a)
    (pred : HCPredecessorBound active (hcNormal t) a) :
    HCOrdered active (hcNormal (hcForwardWalk s (hcFuel s) t a).1) := by
  let out := hcForwardWalk s (hcFuel s) t a
  obtain ⟨_, ho, _⟩ := hcWalk_order_except R (hcFuel s) t a ha ord pred
  have stop := hcWalk_stops s t a (R.subset a ha)
  change hcForwardChoice (out.1 out.2) (hcRead s out.1 (hcRight out.2))
    (hcRead s out.1 (hcDown out.2)) = .stop at stop
  intro p hp q hq edge
  by_cases he : p = out.2
  · subst p
    rcases edge with rfl | rfl
    · have rd : hcRead s out.1 (hcRight out.2) = some (out.1 (hcRight out.2)) := if_pos (R.subset _ hq)
      have hu := hcStop_right _ _ _ (by simpa only [rd] using stop)
      change out.1 out.2 - (out.2.1 : ℤ) ≤ out.1 (hcRight out.2) - (out.2.1 : ℤ)
      omega
    · have rd : hcRead s out.1 (hcDown out.2) = some (out.1 (hcDown out.2)) := if_pos (R.subset _ hq)
      have hu := hcStop_down _ _ _ (by simpa only [rd] using stop)
      change out.1 out.2 - (out.2.1 : ℤ) ≤ out.1 (hcDown out.2) - ((out.2.1 + 1 : ℕ) : ℤ)
      omega
  · exact ho p hp q hq edge he

/-- Column-major order, with row number breaking ties. -/
def hcBefore (a b : Cell) : Prop := a.2 < b.2 ∨ a.2 = b.2 ∧ a.1 < b.1

theorem hcBefore_asymm {a b : Cell} (h : hcBefore a b) : ¬ hcBefore b a := by
  unfold hcBefore at *
  omega

theorem hcEdge_before {a b : Cell} (edge : hcEdge a b) : hcBefore a b := by
  rcases edge with rfl | rfl <;> simp [hcBefore, hcRight, hcDown]

theorem hcColumnOrder_pairwise (s : Finset Cell) :
    (hcColumnOrder s).Pairwise hcBefore := by
  unfold hcColumnOrder
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    exact ((List.pairwise_lt_range.filter _)).imp (fun h => Or.inr ⟨rfl,h⟩)
  · apply List.pairwise_lt_range.imp
    intro i j hij x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact Or.inl hij

private theorem hcScan_sortedSuffix (shape : YoungDiagram) (t h : HCGrid) (cells : List Cell)
    (hs : cells.Pairwise hcBefore) (incl : ∀ a ∈ cells, a ∈ shape.cells)
    (closed : ∀ a ∈ cells, ∀ b ∈ shape.cells, hcEdge a b → b ∈ cells) :
    HCOrdered {c | c ∈ cells}
      (hcNormal (cells.foldr (fun c st => hcInsert shape.cells st c) (t,h)).1) := by
  induction cells with
  | nil => simp [HCOrdered]
  | cons a tail ih =>
    obtain ⟨ahead, tailSort⟩ := List.pairwise_cons.mp hs
    have tailClosed (p : Cell) (hp : p ∈ tail) (q : Cell) (hq : q ∈ shape.cells)
        (e : hcEdge p q) : q ∈ tail := by
      have m := closed p (by simp [hp]) q hq e
      rcases List.mem_cons.mp m with rfl | hq'
      · exact False.elim ((hcBefore_asymm (ahead p hp)) (hcEdge_before e))
      · exact hq'
    let state := tail.foldr (fun c st => hcInsert shape.cells st c) (t,h)
    have prev := ih tailSort (fun x hx => incl x (by simp [hx])) tailClosed
    let active : Set Cell := {c | c ∈ a :: tail}
    have R : HCActiveRegion shape.cells active := {
      subset := incl
      next := closed
      southwest := fun p hm => shape.up_left_mem (le_refl _) (Nat.le_succ p.2) hm }
    have ord : HCOrderedExcept active (hcNormal state.1) a := by
      intro p hp q hq e pn
      have pt : p ∈ tail := (List.mem_cons.mp hp).resolve_left pn
      exact prev p pt q (tailClosed p pt q (incl q hq) e) e
    have pred : HCPredecessorBound active (hcNormal state.1) a := by
      intro p hp e
      rcases List.mem_cons.mp hp with rfl | pt
      · exact False.elim (hcEdge_ne e rfl)
      · exact False.elim ((hcBefore_asymm (ahead p pt)) (hcEdge_before e))
    exact hcWalk_ordered R state.1 a (by simp [active]) ord pred

theorem hcForward_ordered (shape : YoungDiagram) (t : HCGrid) :
    HCOrdered (↑shape.cells : Set Cell) (hcNormal (hcForward shape.cells t).1) := by
  let cells := hcColumnOrder shape.cells
  have incl : ∀ c ∈ cells, c ∈ shape.cells := fun _ h => hcColumnOrder_mem.mp h
  have closed : ∀ a ∈ cells, ∀ b ∈ shape.cells, hcEdge a b → b ∈ cells :=
    fun _ _ _ hb _ => hcColumnOrder_mem.mpr hb
  have sorted := hcScan_sortedSuffix shape t (fun _ => 0) cells
    (hcColumnOrder_pairwise _) incl closed
  intro a ha b hb edge
  have h := sorted a (hcColumnOrder_mem.mpr ha) b (hcColumnOrder_mem.mpr hb) edge
  simpa only [hcForward, List.foldl_reverse, cells] using h

end TableauFleet
