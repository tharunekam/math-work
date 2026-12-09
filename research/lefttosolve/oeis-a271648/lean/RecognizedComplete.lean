import PermutationCoding

namespace OeisA271648.Coding

open Scanner

/-- The frontier part of a colored step before applying the freshness and width
checks. The accepted case and its row bound can be read directly from advance. -/
private def frontier (rows cols : List Demand) (row col rd cd : Demand) :
    Letter → Option (List Demand × List Demand)
  | none => if rd == col then some (rows, cols) else none
  | some (i,j) => do
    let xr ← consume rows i col
    let xc ← consume cols j row
    pure (if j.isNone then xr ++ [rd] else xr, if i.isNone then xc ++ [cd] else xc)

private theorem advance_frontier {m d : Mark} {odd er ec : Bool} {e : Letter}
    (h : advance m odd e er ec = some d) :
    frontier (m.rows.map lower) (m.cols.map lower) (rank er m.usedRows)
      (rank ec m.usedCols) (demand er odd m.usedRows) (demand ec odd m.usedCols) e =
      some (d.rows, d.cols) ∧ d.rows.length ≤ 4 := by
  let nr := m.usedRows + er.toNat
  let nc := m.usedCols + ec.toNat
  let f := frontier (m.rows.map lower) (m.cols.map lower) (rank er m.usedRows)
    (rank ec m.usedCols) (demand er odd m.usedRows) (demand ec odd m.usedCols) e
  have he : advance m odd e er ec = (if 3 < nr || 3 < nc then none else
    f.bind (fun (rr,cc) => if rr.length ≤ 4 && rr.all (fresh nc) && cc.all (fresh nr)
      then some (⟨nr,nc,rr,cc⟩ : Mark) else none)) := by
    dsimp only [f,nr,nc]
    cases e with
    | none =>
      cases heq : demand er odd m.usedRows == rank ec m.usedCols <;>
        simp [advance,frontier,heq]
    | some ej =>
      rcases ej with ⟨i,j⟩
      cases hx : consume (m.rows.map lower) i (rank ec m.usedCols) <;>
        cases hy : consume (m.cols.map lower) j (rank er m.usedRows) <;>
        simp [advance,frontier,hx,hy]
  rw [he] at h
  change f = some (d.rows, d.cols) ∧ d.rows.length ≤ 4
  split at h
  · contradiction
  · cases hf : f with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨rr,cc⟩
      simp only [hf, Option.bind_some] at h
      have hbound : rr.length ≤ 4 := by
        by_contra hbad
        simp [hbad] at h
      split at h
      · cases h
        exact ⟨rfl, hbound⟩
      · contradiction

private theorem consume_sizes {ys rest : List Demand} {xs : List ℕ}
    {i : Option (Fin 4)} {p : Demand} (hl : xs.length = ys.length)
    (hc : consume ys i p = some rest) :
    ∃ a out, takeChoice i xs = some (a,out) ∧ a.isNone = i.isNone ∧
      out.length = rest.length := by
  cases i with
  | none =>
    change some ys = some rest at hc
    cases hc
    exact ⟨none, xs, rfl, rfl, hl⟩
  | some i =>
    have hi : i.val < ys.length := by
      by_contra hb
      have hn : ys[i.val]? = none := List.getElem?_eq_none (by omega)
      simp [consume, hn] at hc
    have hx : i.val < xs.length := by omega
    have hrest : rest = ys.eraseIdx i.val := by
      cases hcmp : ys[i.val]? == some p with
      | false => simp [consume,hcmp] at hc
      | true => exact (by simpa [consume,hcmp] using hc.symm)
    refine ⟨some xs[i.val], xs.eraseIdx i.val, ?_, rfl, ?_⟩
    · simp [takeChoice, takeAt_eq, hx]
    · rw [hrest, List.length_eraseIdx_of_lt hx, List.length_eraseIdx_of_lt hi, hl]

private theorem uncolored_frontier {s : Frame} {rows cols rr cc : List Demand}
    {r c rd cd : Demand} {e : Letter} (t : ℕ)
    (hr : s.rows.length = rows.length) (hc : s.cols.length = cols.length)
    (hf : frontier rows cols r c rd cd e = some (rr,cc)) :
    ∃ u, rawStep s t e = some u ∧ u.rows.length = rr.length ∧ u.cols.length = cc.length := by
  cases e with
  | none =>
    cases hcmp : rd == c with
    | false => simp [frontier,hcmp] at hf
    | true =>
      have heq : (rows,cols) = (rr,cc) := by simpa [frontier,hcmp] using hf
      have hr' : rows = rr := congrArg Prod.fst heq
      have hc' : cols = cc := congrArg Prod.snd heq
      exact ⟨⟨s.rows,s.cols,(t,t)::s.edges⟩,rfl,hr.trans (congrArg List.length hr'),
        hc.trans (congrArg List.length hc')⟩
  | some pair =>
    rcases pair with ⟨i,j⟩
    cases hx : consume rows i c with
    | none => simp [frontier,hx] at hf
    | some xr =>
      cases hy : consume cols j r with
      | none => simp [frontier,hx,hy] at hf
      | some xc =>
        obtain ⟨a,ar,ha,hai,hal⟩ := consume_sizes hr hx
        obtain ⟨b,ac,hb,hbj,hbl⟩ := consume_sizes hc hy
        have hp : (if j.isNone then xr ++ [rd] else xr,
            if i.isNone then xc ++ [cd] else xc) = (rr,cc) := by
          simpa [frontier,hx,hy] using hf
        cases hp
        refine ⟨pairFrame s t a b ar ac, by simp [rawStep,ha,hb], ?_, ?_⟩
        · cases hj : j.isNone <;> simp [pairFrame,keepFresh,hbj,hj,hal]
        · cases hi : i.isNone <;> simp [pairFrame,keepFresh,hai,hi,hbl]

private theorem valid_equal_lengths {s : Frame} {t : ℕ} (h : Valid t s) :
    s.rows.length = s.cols.length := by
  have h1 := h.1.length_eq
  have h2 := h.2.length_eq
  simp [RowSlots,ColSlots] at h1 h2
  omega

private theorem step_of_advance {s : Frame} {m d : Mark} {t : ℕ} {odd er ec : Bool} {e : Letter}
    (hv : Valid t s) (hr : s.rows.length = m.rows.length) (hc : s.cols.length = m.cols.length)
    (ha : advance m odd e er ec = some d) :
    ∃ u, step s t e = some u ∧ u.rows.length = d.rows.length ∧ u.cols.length = d.cols.length := by
  obtain ⟨hf, hbound⟩ := advance_frontier ha
  obtain ⟨u, hu, hru, hcu⟩ := uncolored_frontier (s := s) t (by simpa using hr) (by simpa using hc) hf
  have he := valid_equal_lengths (rawStep_valid hv hu)
  have hbr : u.rows.length ≤ 4 := by omega
  have hbc : u.cols.length ≤ 4 := by omega
  exact ⟨u, by simp [step, hu, hbr, hbc], hru, hcu⟩

private theorem closed_of_acceptsFrom {s : Frame} {m : Mark} {t : ℕ} {odd : Bool}
    (w : List Letter) (hv : Valid t s) (hr : s.rows.length = m.rows.length)
    (hc : s.cols.length = m.cols.length) (ha : acceptsFrom m odd w) :
    ∃ edges, run s t w = some ⟨[], [], edges⟩ := by
  induction w generalizing s m t odd with
  | nil =>
    obtain ⟨hm, _⟩ := ha
    subst m
    have hrow : s.rows = [] := List.length_eq_zero_iff.mp (by simpa [finalMark] using hr)
    have hcol : s.cols = [] := List.length_eq_zero_iff.mp (by simpa [finalMark] using hc)
    refine ⟨s.edges, ?_⟩
    cases s
    simp_all [run]
  | cons e es ih =>
    obtain ⟨er,ec,d,hd,ht⟩ := ha
    obtain ⟨u,hu,hru,hcu⟩ := step_of_advance hv hr hc hd
    obtain ⟨edges,he⟩ := ih (step_valid hv hu) hru hcu ht
    exact ⟨edges, by simpa [run,hu] using he⟩

/-- Thus every accepted word defines a closed uncolored matching, even when
no underlying permutation has yet been supplied. -/
theorem recognized_complete {w : List Letter} (h : Recognized w) :
    ∃ edges, Complete w edges :=
  closed_of_acceptsFrom w valid_empty rfl rfl h

end OeisA271648.Coding
