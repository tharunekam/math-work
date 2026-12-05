import HCInverseReciprocity
import ReverseHookAdvance

namespace TableauFleet

theorem HCWestIn.low_mem {i j : ℕ} {xs : List Cell} (h : HCWestIn i j xs) :
    (i,j) ∈ xs := by
  induction h with
  | here => simp
  | later a _ ih => exact List.mem_cons_of_mem a ih

theorem HCBackTrace.pivot_le_vertex {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (z : Cell) (hz : z ∈ xs) : p.1 ≤ z.1 ∧ p.2 ≤ z.2 := by
  induction tr with
  | done =>
    have eq := List.mem_singleton.mp hz
    subst z
    exact ⟨le_rfl, le_rfl⟩
  | step move trans ih =>
    rcases List.mem_cons.mp hz with rfl | hm
    · exact (HCBackTrace.step move trans).pivot_le
    · exact ih hm

theorem hcSelected_strict {μ : YoungDiagram} {A : Set Cell} {t : HCGrid} {xs : List Cell}
    (R : HCActiveRegion μ.cells A) (ord : HCOrdered A (hcNormal t))
    (inside : ∀ z ∈ xs, z ∈ A) :
    ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j) := by
  intro i j west mem
  have low := inside _ west.low_mem
  have down : (i+1,j) ∈ A := R.next _ low _ mem (Or.inr rfl)
  have cmp := ord _ low _ down (Or.inr rfl : hcEdge (i,j) (i+1,j))
  change t (i,j) - (i : ℤ) ≤ t (i+1,j) - ((i+1 : ℕ) : ℤ) at cmp
  omega

theorem hcHookStart_marker {s : Finset Cell} {h : HCGrid} {p d : Cell}
    (hd : hcEnrolled s h p d) :
    h ((hcHookStart h p d).1,p.2) = -(((hcHookStart h p d).2 : ℤ) - p.2) := by
  have marked : ((hcHookStart h p d).1,p.2) = d := Prod.ext rfl hd.2.1.symm
  rw [marked]
  change h d = -(((p.2 + (-(h d)).toNat : ℕ) : ℤ) - p.2)
  have nonpos := hd.2.2.2
  omega

/-- Replay the selected hook endpoint after reconstructing the entries.
The single preserved marker is all that the inverse rotation needs. -/
theorem hcRecord_after_selected {s : Finset Cell} {t h : HCGrid} {p d : Cell} {xs : List Cell}
    (hd : hcEnrolled s h p d)
    (replay : hcForwardWalk s (hcFuel s) (hcUndoPath xs t) p = (t,hcHookStart h p d)) :
    hcInsert s (hcUndoPath xs t,hcUnrecordGrid p (hcHookStart h p d) h) p = (t,h) := by
  let a := hcHookStart h p d
  have rows : p.1 ≤ a.1 := hd.2.2.1
  have back := hcRecord_unrecord p.1 a.1 rows ((a.2:ℤ)-p.2) (fun i => h (i,p.2))
    (hcHookStart_marker hd)
  have column : (fun i => hcUnrecordGrid p a h (i,p.2)) =
      hcUnrecord p.1 a.1 (fun i => h (i,p.2)) := by
    funext i
    simp [hcUnrecordGrid]
  unfold hcInsert
  rw [replay]
  apply Prod.ext
  · rfl
  · funext c
    by_cases same : c.2 = p.2
    · change (if c.2 = p.2 then hcRecord p.1 a.1 ((a.2:ℤ)-p.2)
          (fun i => hcUnrecordGrid p a h (i,p.2)) c.1 else _) = _
      rw [if_pos same, column, back]
      exact congrArg h (Prod.ext rfl same.symm)
    · simp [hcUnrecordGrid,same]

theorem hcUnrecord_zero_outside {μ : YoungDiagram} {A : Set Cell} {p a : Cell} {h : HCGrid}
    (cover : HCSuffixCovered μ.cells A p) (ha : a ∈ μ) (hr : p.1 ≤ a.1) (hj : p.2 ≤ a.2)
    (cleared : ∀ c, c ∉ A → h c = 0) :
    ∀ c, (c = p ∨ c ∉ A) → hcUnrecordGrid p a h c = 0 := by
  intro c disj
  rcases disj with rfl | out
  · simp [hcUnrecordGrid,hcUnrecord,hr]
  by_cases col : c.2 = p.2
  · have outside : ¬ (p.1 ≤ c.1 ∧ c.1 ≤ a.1) := by
      intro hi
      have mem : c ∈ μ := μ.up_left_mem hi.2 (col ▸ hj) ha
      exact out (cover c mem (Or.inr ⟨col.symm,hi.1⟩))
    have same : (c.1,p.2) = c := Prod.ext rfl col.symm
    simpa [hcUnrecordGrid,hcUnrecord,col,outside,same] using cleared c out
  · simpa [hcUnrecordGrid,col] using cleared c out

end TableauFleet
