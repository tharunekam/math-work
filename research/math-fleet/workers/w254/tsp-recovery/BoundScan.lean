import Magnitude
import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- The bound scan writes only two natural counters and three real registers.
This single frame covers every input label, output label, and saved control. -/
structure BoundFrame (start s : Registers) : Prop where
  natReg : ∀ a, a ≠ 7 → a ≠ 8 → s.natReg a = start.natReg a
  realReg : ∀ a, a ≠ 4 → a ≠ 5 → a ≠ 11 → s.realReg a = start.realReg a
  query : s.query = start.query

private structure RowStart (start : Registers) (n : Nat) (w : Nat → Nat → ℝ)
    (i : Nat) (s : Registers) : Prop extends BoundFrame start s where
  pc : s.pc = 27
  row : s.natReg 7 = i
  total : s.realReg 5 = 1 + squareRows n w i

private structure CellStart (start : Registers) (n : Nat) (w : Nat → Nat → ℝ)
    (i j : Nat) (s : Registers) : Prop extends BoundFrame start s where
  pc : s.pc = 29
  row : s.natReg 7 = i
  col : s.natReg 8 = j
  total : s.realReg 5 = (1 + squareRows n w i) + squareRow n w i j

private theorem bound_cell (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (limit : Nat) {start s : Registers} {i j : Nat}
    (size : start.natReg 0=n) (unit : start.natReg 2=1)
    (more : j<n) (h : CellStart start n w i j s) :
    ∃ t, W254.Exec (program tour) (inputWeight n w) o limit 6 s t ∧
      CellStart start n w i (j+1) t := by
  let pcs : List Nat := [29,30,31,32,33,34]
  let t := follow tour (inputWeight n w) o limit pcs s
  have hn := (h.natReg 0 (by decide) (by decide)).trans size
  have hu := (h.natReg 2 (by decide) (by decide)).trans unit
  have branch : ¬s.natReg 0 ≤ s.natReg 8 := by rw [hn,h.col]; omega
  refine ⟨t,follow_sound tour _ o limit pcs s (by decide) (by
    simp [pcs,aligned,advance,Function.update,h.pc,branch]),?_⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro a ha hb
    simpa [t,pcs,follow,advance,Function.update,ha,hb] using h.natReg a ha hb
  · intro a ha hb hc
    simpa [t,pcs,follow,advance,Function.update,ha,hb,hc] using h.realReg a ha hb hc
  · exact h.query
  · simp [t,pcs,follow,advance]
  · simpa [t,pcs,follow,advance,Function.update] using h.row
  · simp [t,pcs,follow,advance,Function.update,h.col,hu]
  · simp [t,pcs,follow,advance,Function.update,h.row,h.col,h.total,
      squareRow_succ,effectiveWeight,add_assoc]

private theorem bound_row (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (limit : Nat) {start s : Registers} {i : Nat}
    (size : start.natReg 0=n) (unit : start.natReg 2=1)
    (more : i<n) (h : RowStart start n w i s) :
    ∃ t, W254.Exec (program tour) (inputWeight n w) o limit (5+6*n) s t ∧
      RowStart start n w (i+1) t := by
  let pcs : List Nat := [27,28]
  let beginRow := follow tour (inputWeight n w) o limit pcs s
  have hn := (h.natReg 0 (by decide) (by decide)).trans size
  have branch : ¬s.natReg 0 ≤ s.natReg 7 := by rw [hn,h.row]; omega
  have beginStep : W254.Exec (program tour) (inputWeight n w) o limit 2 s beginRow :=
    follow_sound tour _ o limit pcs s (by decide) (by simp [pcs,aligned,advance,h.pc,branch])
  have beginState : CellStart start n w i 0 beginRow := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro a ha hb
      simpa [beginRow,pcs,follow,advance,Function.update,hb] using h.natReg a ha hb
    · exact h.realReg
    · exact h.query
    · simp [beginRow,pcs,follow,advance,branch]
    · simpa [beginRow,pcs,follow,advance,Function.update] using h.row
    · simp [beginRow,pcs,follow,advance,Function.update]
    · simpa [beginRow,pcs,follow,advance,squareRow_zero] using h.total
  have columns : ∀ j, j≤n → ∃ t,
      W254.Exec (program tour) (inputWeight n w) o limit (6*j) beginRow t ∧
      CellStart start n w i j t := by
    intro j
    induction j with
    | zero => intro _; exact ⟨beginRow,.zero _,beginState⟩
    | succ j ih =>
      intro le
      obtain ⟨v,old,hs⟩ := ih (by omega)
      obtain ⟨v',step,new⟩ := bound_cell tour n w o limit size unit (by omega) hs
      exact ⟨v',by simpa only [Nat.mul_succ] using old.trans step,new⟩
  obtain ⟨v,cs,hv⟩ := columns n (Nat.le_refl n)
  let finishPCs : List Nat := [29,35,36]
  let t := follow tour (inputWeight n w) o limit finishPCs v
  have hsize := (hv.natReg 0 (by decide) (by decide)).trans size
  have hu := (hv.natReg 2 (by decide) (by decide)).trans unit
  have lastBranch : v.natReg 0 ≤ v.natReg 8 := by simpa only [hsize,hv.col] using Nat.le_refl n
  have finishStep : W254.Exec (program tour) (inputWeight n w) o limit 3 v t :=
    follow_sound tour _ o limit finishPCs v (by decide) (by
      simp [finishPCs,aligned,advance,hv.pc,lastBranch])
  refine ⟨t,?_,?_⟩
  · have eq : 2+6*n+3=5+6*n := by omega
    exact eq ▸ (beginStep.trans cs).trans finishStep
  · refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro a ha hb
      simpa [t,finishPCs,follow,advance,Function.update,ha] using hv.natReg a ha hb
    · exact hv.realReg
    · exact hv.query
    · simp [t,finishPCs,follow,advance]
    · simp [t,finishPCs,follow,advance,Function.update,hv.row,hu]
    · simpa [t,finishPCs,follow,advance,squareRows_succ,add_assoc] using hv.total

/-- Execute PCs 26–38 on arbitrary input and either program mode. Real register
5 stores D, real register 4 stores 3D+1, which the endpoint-penalty block uses. -/
theorem bound_scan (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (start : Registers) (pc : start.pc=26)
    (size : start.natReg 0=n) (unit : start.natReg 2=1)
    (seed : start.realReg 5=1) (three : start.realReg 2=3) (one : start.realReg 1=1) :
    ∃ t, W254.Exec (program tour) (inputWeight n w) o limit (n*(5+6*n)+4) start t ∧
      BoundFrame start t ∧ t.pc=39 ∧ t.realReg 5=inputMagnitude n w ∧
      t.realReg 4=3*inputMagnitude n w+1 := by
  let pcs : List Nat := [26]
  let beginScan := follow tour (inputWeight n w) o limit pcs start
  have beginStep : W254.Exec (program tour) (inputWeight n w) o limit 1 start beginScan :=
    follow_sound tour _ o limit pcs start (by decide) (by simp [pcs,aligned,pc])
  have beginState : RowStart start n w 0 beginScan := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro a ha _
      simp [beginScan,pcs,follow,advance,Function.update,ha]
    · intro; intros; rfl
    · rfl
    · simp [beginScan,pcs,follow,advance,pc]
    · simp [beginScan,pcs,follow,advance,Function.update]
    · simp [beginScan,pcs,follow,advance,squareRows_zero,seed]
  have rows : ∀ i, i≤n → ∃ t,
      W254.Exec (program tour) (inputWeight n w) o limit (i*(5+6*n)) beginScan t ∧
      RowStart start n w i t := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.zero_mul]
      exact ⟨beginScan,.zero _,beginState⟩
    | succ i ih =>
      intro le
      obtain ⟨v,old,hv⟩ := ih (by omega)
      obtain ⟨v',step,new⟩ := bound_row tour n w o limit size unit (by omega) hv
      exact ⟨v',by simpa only [Nat.succ_mul] using old.trans step,new⟩
  obtain ⟨v,rs,hv⟩ := rows n (Nat.le_refl n)
  let finishPCs : List Nat := [27,37,38]
  let t := follow tour (inputWeight n w) o limit finishPCs v
  have hsize := (hv.natReg 0 (by decide) (by decide)).trans size
  have lastBranch : v.natReg 0 ≤ v.natReg 7 := by simpa only [hsize,hv.row] using Nat.le_refl n
  have h₁ := (hv.realReg 1 (by decide) (by decide) (by decide)).trans one
  have h₃ := (hv.realReg 2 (by decide) (by decide) (by decide)).trans three
  have finishStep : W254.Exec (program tour) (inputWeight n w) o limit 3 v t :=
    follow_sound tour _ o limit finishPCs v (by decide) (by
      simp [finishPCs,aligned,advance,hv.pc,lastBranch])
  refine ⟨t,?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · have eq : 1+n*(5+6*n)+3=n*(5+6*n)+4 := by omega
    exact eq ▸ (beginStep.trans rs).trans finishStep
  · exact hv.natReg
  · intro a ha hb hc
    simpa [t,finishPCs,follow,advance,Function.update,ha] using hv.realReg a ha hb hc
  · exact hv.query
  · simp [t,finishPCs,follow,advance,lastBranch]
  · simpa [t,finishPCs,follow,advance,Function.update,inputMagnitude] using hv.total
  · simp [t,finishPCs,follow,advance,Function.update,h₁,h₃,hv.total,inputMagnitude]

#print axioms bound_scan
end OMA.TspRecovery
