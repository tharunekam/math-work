import ReverseHookTransport
import HookContentPathKeys
import ReverseBarrier

namespace TableauFleet

/-- The upper hook bounds alone ensure that every in-shape pivot has a
nonpositive candidate in its column, including after offsets are unrecorded. -/
def HCHookUpper (μ : YoungDiagram) (h : HCGrid) : Prop :=
  ∀ c ∈ μ.cells, h c ≤ (hcLeg μ.cells c : ℤ)

/-- Evaluation on the pivot column with both product projections reduced. -/
theorem hcUnrecordGrid_on_col (p a : Cell) (h : HCGrid) (i : ℕ) :
    hcUnrecordGrid p a h (i,p.2) =
      (if p.1 ≤ i ∧ i ≤ a.1 then
        if i = p.1 then 0 else h (i-1,p.2) - 1
       else h (i,p.2)) := by
  change (if p.2 = p.2 then _ else _) = _
  exact if_pos rfl

theorem hcUnrecord_upper {μ : YoungDiagram} {p a : Cell} {h : HCGrid}
    (upper : HCHookUpper μ h) : HCHookUpper μ (hcUnrecordGrid p a h) := by
  rintro ⟨i,j⟩ hc
  by_cases hj : j = p.2
  · subst j
    by_cases hi : p.1 ≤ i ∧ i ≤ a.1
    · by_cases eq : i = p.1
      · rw [hcUnrecordGrid_on_col, if_pos hi, if_pos eq]
        exact_mod_cast Nat.zero_le (hcLeg μ.cells (i,p.2))
      · have old : (i-1,p.2) ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl hc
        have hb := upper _ old
        have len : i < μ.colLen p.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
        rw [hcLeg_colLen] at hb ⊢
        rw [hcUnrecordGrid_on_col, if_pos hi, if_neg eq]
        omega
    · rw [hcUnrecordGrid_on_col, if_neg hi]
      exact upper (i,p.2) hc
  · simpa [hcUnrecordGrid,hj] using upper (i,j) hc

theorem hcEnrolled_exists_of_upper {μ : YoungDiagram} {h : HCGrid} {p : Cell}
    (hp : p ∈ μ) (upper : HCHookUpper μ h) : ∃ c, hcEnrolled μ.cells h p c := by
  let i := μ.colLen p.2 - 1
  have plen : p.1 < μ.colLen p.2 := YoungDiagram.mem_iff_lt_colLen.mp hp
  have idx : i < μ.colLen p.2 := by dsimp [i]; omega
  have cell : (i,p.2) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr idx
  have hb := upper _ cell
  rw [hcLeg_colLen] at hb
  refine ⟨(i,p.2), hcColumnOrder_mem.mpr cell, rfl, ?_, ?_⟩
  · change p.1 ≤ μ.colLen p.2 - 1; omega
  · dsimp [i] at hb ⊢
    omega

/-- The lower hook bound places the encoded endpoint inside its actual row. -/
theorem hcHookStart_mem_of_admissible {μ : YoungDiagram} {h : HCGrid} {p c : Cell}
    (admissible : HCHookAdmissible μ h) (hc : hcEnrolled μ.cells h p c) :
    hcHookStart h p c ∈ μ := by
  obtain ⟨listed, col, _, neg⟩ := hc
  have member : c ∈ μ := hcColumnOrder_mem.mp listed
  have lower := (admissible c member).1
  have row : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp member
  rcases c with ⟨i,j⟩
  rw [hcArm_rowLen] at lower
  apply YoungDiagram.mem_iff_lt_rowLen.mpr
  change p.2 + (-(h (i,j))).toNat < μ.rowLen i
  change j = p.2 at col
  change j < μ.rowLen i at row
  omega

/-- A top-row pivot with admissible hook data always has an actual selected
reverse path, for any grid of entries. -/
theorem hcPickPath_firstRow {μ : YoungDiagram} (t : HCGrid) {h : HCGrid} (j : ℕ)
    (member : (0,j) ∈ μ) (admissible : HCHookAdmissible μ h) :
    ∃ path, hcPickPath μ.cells t h (0,j) = some path := by
  obtain ⟨c,hc⟩ := hcEnrolled_exists_of_upper member (fun z hz => (admissible z hz).2)
  apply hcPickPath_exists_of_total hc
  intro z hz
  have hm := hcHookStart_mem_of_admissible admissible hz
  obtain ⟨path, hp⟩ := hcBackPath_firstRow t j (hcHookStart h (0,j) z) hm
    (by change j ≤ j + _; omega)
  exact ⟨path, hz, hm, hp⟩

end TableauFleet
