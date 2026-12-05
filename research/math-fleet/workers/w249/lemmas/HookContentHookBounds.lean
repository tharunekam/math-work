import HookContentInvariants

/-! # Bounds for the hook tabloid recorded by a southeast slide -/

namespace TableauFleet

theorem hcArm_rowLen (shape : YoungDiagram) (i j : ℕ) :
    hcArm shape.cells (i, j) = shape.rowLen i - (j + 1) := by
  have eq : (shape.cells.filter fun u => u.1 = i ∧ j < u.2) =
      (Finset.Ico (j + 1) (shape.rowLen i)).image (fun k => (i, k)) := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨h, rfl, hj⟩
      exact ⟨b, ⟨by omega, YoungDiagram.mem_iff_lt_rowLen.mp h⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hw⟩, eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hw, rfl, by omega⟩
  unfold hcArm
  change (shape.cells.filter fun u => u.1 = i ∧ j < u.2).card = _
  rw [eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp

theorem hcLeg_colLen (shape : YoungDiagram) (i j : ℕ) :
    hcLeg shape.cells (i, j) = shape.colLen j - (i + 1) := by
  have eq : (shape.cells.filter fun u => u.2 = j ∧ i < u.1) =
      (Finset.Ico (i + 1) (shape.colLen j)).image (fun k => (k, j)) := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨h, rfl, hi⟩
      exact ⟨a, ⟨by omega, YoungDiagram.mem_iff_lt_colLen.mp h⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hw⟩, eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hw, rfl, by omega⟩
  unfold hcLeg
  change (shape.cells.filter fun u => u.2 = j ∧ i < u.1).card = _
  rw [eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

def HCHookAdmissible (shape : YoungDiagram) (h : HCGrid) : Prop :=
  ∀ c ∈ shape.cells, -(hcArm shape.cells c : ℤ) ≤ h c ∧ h c ≤ (hcLeg shape.cells c : ℤ)

theorem hcZero_admissible (shape : YoungDiagram) :
    HCHookAdmissible shape (fun _ => 0) := by
  intro c _
  change -(hcArm shape.cells c : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ hcLeg shape.cells c
  constructor <;> omega

theorem hcRecord_admissible (shape : YoungDiagram) (h : HCGrid)
    (i j u v : ℕ) (hij : i ≤ u) (hjv : j ≤ v) (huv : (u,v) ∈ shape)
    (hbound : HCHookAdmissible shape h) :
    HCHookAdmissible shape (fun c => if c.2 = j then
      hcRecord i u ((v : ℤ) - j) (fun r => h (r,j)) c.1 else h c) := by
  rintro ⟨r,col⟩ hcell
  by_cases hj : col = j
  · subst col
    change -(hcArm shape.cells (r,j) : ℤ) ≤ (if j = j then _ else _) ∧
      (if j = j then _ else _) ≤ (hcLeg shape.cells (r,j) : ℤ)
    simp only [if_pos rfl]
    by_cases hin : i ≤ r ∧ r ≤ u
    · by_cases he : r = u
      · subst r
        have wide : v < shape.rowLen u := YoungDiagram.mem_iff_lt_rowLen.mp huv
        rw [hcArm_rowLen, hcLeg_colLen]
        simp only [hcRecord, if_pos hin, if_pos rfl]
        constructor <;> omega
      · have hm : (r+1,j) ∈ shape := shape.up_left_mem (by omega) hjv huv
        have more := hbound (r+1,j) hm
        have rlen := shape.rowLen_anti r (r+1) (by omega)
        have colLen : r+1 < shape.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hm
        have rowLen : j < shape.rowLen (r+1) := YoungDiagram.mem_iff_lt_rowLen.mp hm
        rw [hcArm_rowLen, hcLeg_colLen] at more ⊢
        simp only [hcRecord, if_pos hin, if_neg he]
        change -(↑(shape.rowLen r - (j+1)) : ℤ) ≤ h (r+1,j) + 1 ∧
          h (r+1,j) + 1 ≤ (↑(shape.colLen j - (r+1)) : ℤ)
        constructor <;> omega
    · simpa only [hcRecord, hin, if_false] using hbound (r,j) hcell
  · simpa only [hj, if_false] using hbound (r,col) hcell

/-- Every individual HC insertion preserves the true hook intervals. -/
theorem hcInsert_hook_admissible (shape : YoungDiagram) (t h : HCGrid) (c : Cell)
    (hc : c ∈ shape.cells) (hh : HCHookAdmissible shape h) :
    HCHookAdmissible shape (hcInsert shape.cells (t,h) c).2 := by
  obtain ⟨hm, hi, hj, _⟩ := hcWalk_preserves shape.cells (hcFuel shape.cells) t c hc
  exact hcRecord_admissible shape h c.1 c.2 _ _ hi hj hm hh

end TableauFleet
