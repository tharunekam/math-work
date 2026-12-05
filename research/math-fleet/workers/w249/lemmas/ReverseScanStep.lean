import ReverseScanLayout
import ReverseScanHistory
import ReverseHookReset

namespace TableauFleet

/-- The remaining vertices still form an ordered tableau; all preceding
hooks have been cleared and their output entries have their final bounds. -/
structure HCReverseState (μ : YoungDiagram) (k : ℕ) (cells : List Cell) (t h : HCGrid) :
    Prop where
  ordered : HCOrdered {z | z ∈ cells} (hcNormal t)
  hooks : HCHookAdmissible μ h
  cleared : ∀ z, z ∉ cells → h z = 0
  fixed : ∀ z ∈ μ.cells, z ∉ cells → 1+(z.1:ℤ)-z.2 ≤ t z ∧ t z ≤ k
  outside : ∀ z ∉ μ.cells, t z = 1
  pivot : ∀ p rest, cells = p::rest → HCPivotData μ k p t h

/-- One actual extraction preserves the full finite-scan invariant and is
undone by one actual forward insertion, including the hook grid. -/
theorem hcReverseState_step {μ : YoungDiagram} {k : ℕ} {p : Cell} {tail : List Cell}
    {t h : HCGrid} (layout : HCSuffixLayout μ (p::tail))
    (state : HCReverseState μ k (p::tail) t h) :
    ∃ t' h', hcExtract μ.cells (t,h) p = some (t',h') ∧
      hcInsert μ.cells (t',h') p = (t,h) ∧ HCReverseState μ k tail t' h' := by
  obtain ⟨marks,f,numeric,covered,allFloors,xs,picked⟩ := state.pivot p tail rfl
  obtain ⟨d,candidate⟩ := (hcPickPath_minimum μ.cells t h p xs picked).1
  let a := hcHookStart h p d
  let t' := hcUndoPath xs t
  let h' := hcUnrecordGrid p a h
  have hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs := candidate.2.2
  have ha : a ∈ μ := candidate.2.1
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨rest,head⟩ := tr.head
  have hhead : xs.head? = some a := by simp [head]
  have inShape : ∀ z ∈ xs, z ∈ μ.cells := hcBackPath_mem _ _ _ _ _ _ ha hx
  have inActive (z : Cell) (hz : z ∈ xs) : z ∈ p::tail := by
    obtain ⟨row,col⟩ := tr.pivot_le_member hz
    exact layout.complete p List.mem_cons_self z (inShape z hz)
      (by by_cases same : p.2=z.2; exact Or.inr ⟨same,row⟩; exact Or.inl (by omega))
  have strict := hcSelected_strict layout.region state.ordered inActive
  have floor := allFloors d xs candidate
  have admissible : HCHookAdmissible μ h' :=
    hcHookAdmissible_after_pick picked hx ha strict state.hooks
  obtain ⟨nextNumeric,pivotBound⟩ := hcOC_advance tr t inShape inActive state.ordered
    numeric (hcCovered_disjoint covered floor)
  have newCover := hcCovered_advance covered tr
  obtain ⟨newOrder,replay⟩ := hcBackPath_forward_reciprocal layout.region p a
    (layout.complete p List.mem_cons_self) layout.col_le t state.ordered _ xs hx inActive
  have fresh : ∀ z, z ∉ p::tail → t' z = t z := by
    intro z hz
    exact hcUndoPath_off xs t z (fun hm => hz (inActive z hm))
  have nohead (z : Cell) (mem : z ∈ tail) : z ≠ p := by
    intro eq
    have early := (List.pairwise_cons.mp layout.sorted).1 z mem
    rw [eq] at early
    unfold hcBefore at early
    omega
  refine ⟨t',h',?_,hcRecord_after_selected candidate.1 replay,?_⟩
  · change (hcPickPath μ.cells t h p).bind (fun ys => ys.head?.bind (fun last =>
        some (hcUndoPath ys t, hcUnrecordGrid p last h))) = some (t',h')
    rw [picked]
    change xs.head?.bind (fun last => some (hcUndoPath xs t, hcUnrecordGrid p last h)) = _
    rw [hhead]
    change some (hcUndoPath xs t, hcUnrecordGrid p a h) = some (t',h')
    rfl
  · refine ⟨?_,admissible,?_,?_,?_,?_⟩
    · intro u hu v hv edge
      exact newOrder u (List.mem_cons_of_mem p hu) v (List.mem_cons_of_mem p hv) edge (nohead u hu)
    · intro z notTail
      apply hcUnrecord_zero_outside (layout.complete p List.mem_cons_self) ha
        tr.pivot_le.1 tr.pivot_le.2 state.cleared z
      by_cases eq : z=p
      · exact Or.inl eq
      · exact Or.inr (fun mem => notTail ((List.mem_cons.mp mem).resolve_left eq))
    · intro z hm notTail
      by_cases eq : z=p
      · exact eq.symm ▸ pivotBound
      · have old : z ∉ p::tail := fun mem => notTail ((List.mem_cons.mp mem).resolve_left eq)
        rw [fresh z old]
        exact state.fixed z hm old
    · intro z hnot
      have out : z ∉ p::tail := fun mem => hnot (layout.subset z mem)
      rw [fresh z out]
      exact state.outside z hnot
    · intro q more splitTail
      subst tail
      have mem : q ∈ μ := layout.subset q (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases layout.successor with next | newCol
      · rw [next] at mem ⊢
        obtain ⟨c,enrolled⟩ := hcEnrolled_exists_of_upper mem (fun z hz => (admissible z hz).2)
        refine ⟨marks ∪ {z | HCWestWritten xs z},hcAdvanceFloor f p xs,nextNumeric,newCover,
          hcCandidatesAbove_after_pick picked hx ha floor allFloors strict,?_⟩
        exact hcPickPath_exists_of_total enrolled (hcCandidates_after_pick picked hx ha strict)
      · obtain ⟨cols,row⟩ := newCol
        rcases q with ⟨i,j⟩
        change i = 0 at row
        subst i
        exact hcPivotData_first mem admissible (hcOC_next_column nextNumeric cols)

end TableauFleet
