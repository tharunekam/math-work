import ReverseHookBounds
import ShiftedCandidates
import UnshiftedCandidates

namespace TableauFleet

/-- Every newly enrolled hook reaches the next pivot, using the actual
unrecorded hooks and the actual grid obtained by undoing the selected path. -/
theorem hcCandidates_after_pick {μ : YoungDiagram} {t h : HCGrid} {p a : Cell} {xs : List Cell}
    (picked : hcPickPath μ.cells t h p = some xs)
    (hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs) (ha : a ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (c : Cell) (hc : hcEnrolled μ.cells (hcUnrecordGrid p a h) (hcDown p) c) :
    ∃ path, hcCandidatePath μ.cells (hcUndoPath xs t) (hcUnrecordGrid p a h) (hcDown p) c path := by
  rcases hcEnrolled_after_unrecord hc with z | shifted | same
  · have member : c ∈ μ := hcColumnOrder_mem.mp hc.1
    obtain ⟨path, hp⟩ := hcBackPath_sameColumn μ (hcUndoPath xs t) (hcDown p) c member hc.2.1 hc.2.2.1
    exact ⟨path, hc, z.2.2.2.symm ▸ member, z.2.2.2.symm ▸ hp⟩
  · obtain ⟨d, high, hd, eq⟩ := shifted
    obtain ⟨old, ho, order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 d hd
    obtain ⟨path, hpath, _⟩ := hcShiftedCandidate_reaches hx ho.2.2 order high ha strict
    obtain ⟨member,_,_⟩ := hcShiftedCandidate_safe hx ho.2.2 order high ha
    exact ⟨path, hc, eq.symm ▸ member, eq.symm ▸ hpath⟩
  · obtain ⟨below, hold, eq⟩ := same
    obtain ⟨old, ho, order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 c hold
    obtain ⟨path, hpath⟩ := hcUnshiftedCandidate_reaches hx ho.2.2 order below ho.2.1 strict
    exact ⟨path, hc, eq.symm ▸ ho.2.1, eq.symm ▸ hpath⟩

/-- Unrecording the selected path preserves both hook bounds. The lower
bound is recovered from the in-shape endpoint for each new negative hook. -/
theorem hcHookAdmissible_after_pick {μ : YoungDiagram} {t h : HCGrid} {p a : Cell} {xs : List Cell}
    (picked : hcPickPath μ.cells t h p = some xs)
    (hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs) (ha : a ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (old : HCHookAdmissible μ h) : HCHookAdmissible μ (hcUnrecordGrid p a h) := by
  rintro ⟨i,j⟩ member
  refine ⟨?_, hcUnrecord_upper (fun c hc => (old c hc).2) _ member⟩
  by_cases same : j = p.2
  · subst j
    by_cases hin : p.1 ≤ i ∧ i ≤ a.1
    · by_cases start : i = p.1
      · have reset : hcUnrecordGrid p a h (i,p.2) = 0 := by
          simp only [hcUnrecordGrid,if_pos rfl,hcUnrecord,if_pos hin,if_pos start]
        rw [reset]
        omega
      · by_cases nonpos : hcUnrecordGrid p a h (i,p.2) ≤ 0
        · have enrolled : hcEnrolled μ.cells (hcUnrecordGrid p a h) (hcDown p) (i,p.2) :=
            ⟨hcColumnOrder_mem.mpr member,rfl,by change p.1+1 ≤ i; omega,nonpos⟩
          obtain ⟨q,candidate⟩ := hcCandidates_after_pick picked hx ha strict _ enrolled
          have bound := YoungDiagram.mem_iff_lt_rowLen.mp candidate.2.1
          change p.2 + (-(hcUnrecordGrid p a h (i,p.2))).toNat < μ.rowLen i at bound
          rw [hcArm_rowLen]
          omega
        · omega
    · simpa [hcUnrecordGrid,hcUnrecord,hin] using (old (i,p.2) member).1
  · simpa [hcUnrecordGrid,same] using (old (i,j) member).1

/-- A whole HC* induction step down a column. The endpoint is supplied
by the genuine selected path, its row is used to roll the hook entries,
both hook bounds persist, and the next actual picker returns a path. -/
theorem hcPickPath_next {μ : YoungDiagram} {t h : HCGrid} {p : Cell} {xs : List Cell}
    (picked : hcPickPath μ.cells t h p = some xs) (next : hcDown p ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (admissible : HCHookAdmissible μ h) :
    ∃ a tail, xs = a::tail ∧
      HCHookAdmissible μ (hcUnrecordGrid p a h) ∧
      ∃ path, hcPickPath μ.cells (hcUndoPath xs t) (hcUnrecordGrid p a h) (hcDown p) = some path := by
  obtain ⟨d, hd⟩ := (hcPickPath_minimum μ.cells t h p xs picked).1
  let a := hcHookStart h p d
  obtain ⟨tail, head⟩ := (hcBackPath_trace _ _ _ _ _ _ hd.2.2).head
  have adm := hcHookAdmissible_after_pick picked hd.2.2 hd.2.1 strict admissible
  obtain ⟨c, enrolled⟩ := hcEnrolled_exists_of_upper next (fun c hc => (adm c hc).2)
  exact ⟨a, tail, head, adm, hcPickPath_exists_of_total enrolled
    (hcCandidates_after_pick picked hd.2.2 hd.2.1 strict)⟩

end TableauFleet
