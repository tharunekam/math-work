import HookContentPathMinimum
import HookContentBounds

namespace TableauFleet

/-- The exact hook component installed by a successful extraction. -/
def hcUnrecordGrid (p a : Cell) (h : HCGrid) : HCGrid := fun c =>
  if c.2 = p.2 then
    hcUnrecord p.1 a.1 (fun i => h (i,p.2)) c.1
  else h c

/-- At the next pivot in the same column, an enrolled hook is either the
new zero from an old +1, the diagonal translate of a nonpositive old hook,
or an unchanged source below the preceding path endpoint. -/
theorem hcEnrolled_after_unrecord {μ : YoungDiagram} {p a c : Cell} {h : HCGrid}
    (hc : hcEnrolled μ.cells (hcUnrecordGrid p a h) (hcDown p) c) :
    ((p.1 < c.1 ∧ c.1 ≤ a.1 ∧ h (c.1-1,p.2) = 1 ∧
      hcHookStart (hcUnrecordGrid p a h) (hcDown p) c = c) ∨
     (∃ d : Cell, d.1 < a.1 ∧ hcEnrolled μ.cells h p d ∧
       hcHookStart (hcUnrecordGrid p a h) (hcDown p) c =
         ((hcHookStart h p d).1+1,(hcHookStart h p d).2+1)) ∨
     (a.1 < c.1 ∧ hcEnrolled μ.cells h p c ∧
       hcHookStart (hcUnrecordGrid p a h) (hcDown p) c = hcHookStart h p c)) := by
  obtain ⟨listed, column, lower, neg⟩ := hc
  change c.2 = p.2 at column
  change p.1 + 1 ≤ c.1 at lower
  by_cases inside : c.1 ≤ a.1
  · have interval : p.1 ≤ c.1 ∧ c.1 ≤ a.1 := ⟨by omega, inside⟩
    have different : c.1 ≠ p.1 := by omega
    have value : hcUnrecordGrid p a h c = h (c.1-1,p.2) - 1 := by
      simp [hcUnrecordGrid, hcUnrecord, column, interval, different]
    rw [value] at neg
    by_cases one : h (c.1-1,p.2) = 1
    · left
      refine ⟨by omega, inside, one, ?_⟩
      apply Prod.ext
      · rfl
      · change p.2 + (-(hcUnrecordGrid p a h c)).toNat = c.2
        rw [value, one]
        simpa using column.symm
    · right; left
      let d : Cell := (c.1-1,p.2)
      have member : d ∈ μ := by
        have cm : c ∈ μ := hcColumnOrder_mem.mp listed
        exact μ.up_left_mem (Nat.sub_le _ _) (by omega : p.2 ≤ c.2) cm
      refine ⟨d, by change c.1-1 < a.1; omega,
        ⟨hcColumnOrder_mem.mpr member,rfl,by change p.1 ≤ c.1-1; omega,
          by change h (c.1-1,p.2) ≤ 0; omega⟩, ?_⟩
      apply Prod.ext
      · change c.1 = (c.1-1)+1; omega
      · change p.2 + (-(hcUnrecordGrid p a h c)).toNat =
          p.2 + (-(h (c.1-1,p.2))).toNat + 1
        rw [value]
        omega
  · right; right
    have outside : ¬ (p.1 ≤ c.1 ∧ c.1 ≤ a.1) := fun h => inside h.2
    have value : hcUnrecordGrid p a h c = h c := by
      simp only [hcUnrecordGrid, if_pos column, hcUnrecord, if_neg outside]
      exact congrArg h (Prod.ext rfl column.symm)
    exact ⟨by omega, ⟨listed, column, by omega, value ▸ neg⟩, by
      apply Prod.ext
      · rfl
      · change p.2 + (-(hcUnrecordGrid p a h c)).toNat = p.2 + (-(h c)).toNat
        rw [value]⟩

end TableauFleet
