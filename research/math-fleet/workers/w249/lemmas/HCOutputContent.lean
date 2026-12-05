import HCUndoSources
import HookContentTrace

namespace TableauFleet

/-- The ordinary numerical bounds during a single column of the reverse
scan. Only previously written eastern endpoints may be one unit below
the sharp row bound. -/
structure HCOCBounds (s : Finset Cell) (k column : ℕ) (marked : Set Cell) (t : HCGrid) : Prop where
  upper : ∀ z ∈ s, t z ≤ (k : ℤ)
  weak : ∀ z ∈ s, (z.1 : ℤ) - column ≤ t z
  sharp : ∀ z ∈ s, z ∉ marked → 1 + (z.1 : ℤ) - column ≤ t z

theorem hcTableau_rowLower {shape : YoungDiagram} {k : ℕ} (T : HCTableau shape k)
    (i j : ℕ) (hi : (i,j) ∈ shape.cells) : 1 + (i : ℤ) ≤ T.entry i j := by
  induction i with
  | zero => simpa using T.positive 0 j
  | succ i ih =>
    have hp : (i,j) ∈ shape.cells := shape.up_left_mem (Nat.le_succ i) le_rfl hi
    have old := ih hp
    have next := T.cols (Nat.lt_succ_self i) hi
    omega

theorem hcOC_initial {shape : YoungDiagram} {k : ℕ} (T : HCTableau shape k) :
    HCOCBounds shape.cells k 0 ∅ (hcTableauGrid T) := by
  constructor
  · rintro ⟨i,j⟩ hi
    exact T.bounded i j hi
  · rintro ⟨i,j⟩ hi
    have := hcTableau_rowLower T i j hi
    change (i : ℤ) - 0 ≤ T.entry i j
    omega
  · rintro ⟨i,j⟩ hi _
    simpa only [Nat.cast_zero, sub_zero] using hcTableau_rowLower T i j hi

theorem hcOC_next_column {s : Finset Cell} {k j j' : ℕ} {marked : Set Cell} {t : HCGrid}
    (h : HCOCBounds s k j marked t) (hinc : j < j') :
    HCOCBounds s k j' ∅ t := by
  refine ⟨h.upper,fun z hz => ?_,fun z hz _ => ?_⟩
  all_goals have low := h.weak z hz; omega

/-- Advance the numerical OC* invariant by one actual backward path. The
floor invariant from the path-selection proof supplies precisely avoidance
of earlier horizontal writes in this pivot column. -/
theorem hcOC_advance {shape : YoungDiagram} {k : ℕ} {p origin : Cell} {path : List Cell}
    {marked A : Set Cell} (tr : HCBackTrace p origin path) (t : HCGrid)
    (inShape : ∀ z ∈ path, z ∈ shape.cells) (inActive : ∀ z ∈ path, z ∈ A)
    (ord : HCOrdered A (hcNormal t)) (old : HCOCBounds shape.cells k p.2 marked t)
    (clean : ∀ z ∈ path, z ∉ marked) :
    HCOCBounds shape.cells k p.2 (marked ∪ {z | HCWestWritten path z}) (hcUndoPath path t) ∧
      (1 + (p.1 : ℤ) - p.2 ≤ hcUndoPath path t p ∧ hcUndoPath path t p ≤ k) := by
  have originIn := tr.start_mem
  have oLower := old.sharp origin (inShape _ originIn) (clean _ originIn)
  have oUpper := old.upper origin (inShape _ originIn)
  have po := tr.pivot_le
  have all (z : Cell) (hz : z ∈ shape.cells) :
      hcUndoPath path t z ≤ (k : ℤ) ∧
      (z.1 : ℤ) - p.2 ≤ hcUndoPath path t z ∧
      (z ∉ marked ∪ {u | HCWestWritten path u} →
        1 + (z.1 : ℤ) - p.2 ≤ hcUndoPath path t z) := by
    rcases hcUndoPath_sources tr t z with ⟨rfl,h⟩ | ⟨_,h⟩ | ⟨b,hb,hz',write,h⟩ |
      ⟨b,hb,hm,hz',h⟩
    · rw [h]
      exact ⟨oUpper,by omega,fun _ => by omega⟩
    · rw [h]
      exact ⟨old.upper z hz,old.weak z hz,fun hfree => old.sharp z hz
        (fun hbad => hfree (Or.inl hbad))⟩
    · have lo := old.sharp b (inShape _ hb) (clean _ hb)
      have up := old.upper b (inShape _ hb)
      have row := congrArg Prod.fst hz'
      change z.1 = b.1 at row
      rw [h]
      exact ⟨by omega,by omega,fun hfree => False.elim (hfree (Or.inr write))⟩
    · have lo := old.sharp b (inShape _ hb) (clean _ hb)
      have up := old.upper z hz
      have ordered := ord b (inActive _ hb) z (inActive _ hm) (Or.inr hz')
      have row := congrArg Prod.fst hz'
      change z.1 = b.1+1 at row
      unfold hcNormal at ordered
      rw [h]
      exact ⟨by omega,by omega,fun _ => by omega⟩
  have hp : p ∈ path := by
    induction tr with
    | done => simp
    | step _ _ ih => exact List.mem_cons_of_mem _ ih
  have entry : hcUndoPath path t p = t origin := by
    induction tr generalizing t with
    | done => rfl
    | @step a b xs edge tail ih =>
      rw [hcUndoPath_peel tail, ih]
      simp [hcUndoEdge]
  refine ⟨⟨fun z hz => (all z hz).1,fun z hz => (all z hz).2.1,
    fun z hz => (all z hz).2.2⟩,?_⟩
  rw [entry]
  exact ⟨by omega,oUpper⟩

theorem hcOC_fixed_before {p origin z : Cell} {path : List Cell} (tr : HCBackTrace p origin path)
    (t : HCGrid) (before : hcBefore z p) : hcUndoPath path t z = t z := by
  apply hcUndoPath_off
  intro hm
  obtain ⟨row,col⟩ := tr.pivot_le_member hm
  unfold hcBefore at before
  omega

/-- Package the resulting bounded grid without a count or enumeration
argument. Each signed coordinate is the exact output of the inverse scan. -/
def hcContentOfOutput (shape : YoungDiagram) (k : ℕ) (t : HCGrid)
    (bounds : ∀ z ∈ shape.cells, 1 + (z.1 : ℤ) - z.2 ≤ t z ∧ t z ≤ k) :
    HCSignedContent k shape.cells := fun z => ⟨t z.val,bounds z.val z.property⟩

theorem hcContentGrid_output (shape : YoungDiagram) (k : ℕ) (t : HCGrid)
    (bounds : ∀ z ∈ shape.cells, 1 + (z.1 : ℤ) - z.2 ≤ t z ∧ t z ≤ k)
    (out : ∀ z ∉ shape.cells, t z = 1) :
    hcContentGrid (hcContentOfOutput shape k t bounds) = t := by
  funext c
  by_cases hc : c ∈ shape.cells
  · simp [hcContentGrid, hcContentOfOutput, hc]
  · simp [hcContentGrid, hc, out c hc]

end TableauFleet
