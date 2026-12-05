import HookContentSelectedPath
import Init.Data.Order.Ord

namespace TableauFleet

/-- A source enrolled in the actual finite, column-major list. -/
def hcEnrolled (s : Finset Cell) (h : HCGrid) (pivot c : Cell) : Prop :=
  c ∈ hcColumnOrder s ∧ c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0

def hcHookStart (h : HCGrid) (pivot c : Cell) : Cell :=
  (c.1, pivot.2 + (-(h c)).toNat)

/-- A concrete reverse trace from a particular enrolled hook entry. -/
def hcCandidatePath (s : Finset Cell) (t h : HCGrid) (pivot c : Cell)
    (p : List Cell) : Prop :=
  hcEnrolled s h pivot c ∧ hcHookStart h pivot c ∈ s ∧
    hcBackPath s t pivot (s.card + 1) (hcHookStart h pivot c) = some p

private abbrev enrolledList (s : Finset Cell) (h : HCGrid) (pivot : Cell) :=
  (hcColumnOrder s).filter fun c => decide (c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0)

private abbrev trace (s : Finset Cell) (t h : HCGrid) (pivot c : Cell) :=
  if hcHookStart h pivot c ∈ s then hcBackPath s t pivot (s.card+1) (hcHookStart h pivot c)
  else none

private theorem mem_enrolled (s : Finset Cell) (h : HCGrid) (o c : Cell) :
    c ∈ enrolledList s h o ↔ hcEnrolled s h o c := by
  simp [enrolledList, hcEnrolled]

private theorem traced_iff {s : Finset Cell} {t h : HCGrid} {o c : Cell} {p : List Cell}
    (hc : hcEnrolled s h o c) : trace s t h o c = some p ↔ hcCandidatePath s t h o c p := by
  by_cases hin : hcHookStart h o c ∈ s <;> simp [trace, hcCandidatePath, hc, hin]

private theorem mapM_correspondence {α β : Type*} (f : α → Option β)
    (xs : List α) (ys : List β) (h : xs.mapM f = some ys) :
    (∀ a ∈ xs, ∃ b ∈ ys, f a = some b) ∧ (∀ b ∈ ys, ∃ a ∈ xs, f a = some b) := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ([] : List β) = ys := by simpa using h
    simp
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at h
      | some rest =>
        obtain rfl : y :: rest = ys := by simpa [List.mapM_cons, hx, ht] using h
        obtain ⟨left, right⟩ := ih rest ht
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ht'
          · exact ⟨y, List.mem_cons_self, hx⟩
          · obtain ⟨b,hb,eq⟩ := left _ ht'
            exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | ht'
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨a,ha,eq⟩ := right _ ht'
            exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

private abbrev atMost (p q : List Cell) := compare (hcPathKey p) (hcPathKey q) ≠ .gt

private theorem atMost_refl (p : List Cell) : atMost p p := by
  simp [atMost, Std.ReflOrd.compare_self]

private theorem atMost_trans {p q r : List Cell} (h : atMost p q) (k : atMost q r) :
    atMost p r :=
  Ordering.ne_gt_iff_isLE.mpr (Std.TransOrd.isLE_trans
    (Ordering.ne_gt_iff_isLE.mp h) (Ordering.ne_gt_iff_isLE.mp k))

private theorem earlier_bounds (p q : List Cell) :
    atMost (hcEarlierPath p q) p ∧ atMost (hcEarlierPath p q) q := by
  by_cases h : compare (hcPathKey p) (hcPathKey q) = .gt
  · have swap := Std.OrientedOrd.eq_swap (a := hcPathKey q) (b := hcPathKey p)
    rw [h] at swap
    rw [hcEarlierPath, if_pos h]
    exact ⟨by simp [atMost, swap], atMost_refl q⟩
  · rw [hcEarlierPath, if_neg h]
    exact ⟨atMost_refl p, h⟩

private theorem fold_minimum (first : List Cell) (tail : List (List Cell)) :
    tail.foldl hcEarlierPath first ∈ first :: tail ∧
      ∀ q ∈ first :: tail, atMost (tail.foldl hcEarlierPath first) q := by
  induction tail generalizing first with
  | nil => exact ⟨by simp, by simpa using atMost_refl first⟩
  | cons a tail ih =>
    let picked := hcEarlierPath first a
    obtain ⟨member, minimal⟩ := ih picked
    have which : picked = first ∨ picked = a := by
      dsimp [picked, hcEarlierPath]
      split <;> simp
    obtain ⟨h₁,h₂⟩ := earlier_bounds first a
    constructor
    · rcases List.mem_cons.mp member with h | h
      · rcases which with hw | hw
        · exact List.mem_cons.mpr (Or.inl (h.trans hw))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (h.trans hw))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · intro q hq
      have hp := minimal picked List.mem_cons_self
      rcases List.mem_cons.mp hq with rfl | other
      · exact atMost_trans hp h₁
      · rcases List.mem_cons.mp other with rfl | hr
        · exact atMost_trans hp h₂
        · exact minimal _ (List.mem_cons_of_mem _ hr)

/-- The selected path is a trace from an actual nonpositive hook cell.
Every enrolled hook yields its full trace, and the selected key precedes or
equals its key in the comparison used by the algorithm. -/
theorem hcPickPath_minimum (s : Finset Cell) (t h : HCGrid) (o : Cell) (p : List Cell)
    (picked : hcPickPath s t h o = some p) :
    (∃ c, hcCandidatePath s t h o c p) ∧
    ∀ c, hcEnrolled s h o c → ∃ q, hcCandidatePath s t h o c q ∧
      compare (hcPathKey p) (hcPathKey q) ≠ .gt := by
  change ((enrolledList s h o).mapM (trace s t h o)).bind (fun ps => match ps with
    | [] => none | first :: tail => some (tail.foldl hcEarlierPath first)) = some p at picked
  cases hs : (enrolledList s h o).mapM (trace s t h o) with
  | none => simp [hs] at picked
  | some paths =>
    obtain ⟨fromCell, fromPath⟩ := mapM_correspondence _ _ _ hs
    cases paths with
    | nil => simp [hs] at picked
    | cons first tail =>
      have chosen : tail.foldl hcEarlierPath first = p := by simpa [hs] using picked
      obtain ⟨hm,hl⟩ := fold_minimum first tail
      rw [chosen] at hm hl
      constructor
      · obtain ⟨c, hc, e⟩ := fromPath p hm
        exact ⟨c, (traced_iff ((mem_enrolled _ _ _ _).mp hc)).mp e⟩
      · intro c hc
        obtain ⟨q,hq,e⟩ := fromCell c ((mem_enrolled _ _ _ _).mpr hc)
        exact ⟨q, (traced_iff hc).mp e, hl q hq⟩

theorem hcPickPath_le_candidate {s : Finset Cell} {t h : HCGrid} {o c : Cell} {p q : List Cell}
    (picked : hcPickPath s t h o = some p) (hq : hcCandidatePath s t h o c q) :
    compare (hcPathKey p) (hcPathKey q) ≠ .gt := by
  obtain ⟨q', hq', hle⟩ := (hcPickPath_minimum s t h o p picked).2 c hq.1
  have eq := Option.some.inj (hq'.2.2.symm.trans hq.2.2)
  exact eq ▸ hle

end TableauFleet
