import Paths

namespace OMA.TspRecovery
open OMA.S_mo_515627

def machineEffective (s : Registers) (w : Nat → Nat → ℝ) (x y : Nat) : ℝ :=
  if s.natReg 20 ≤ s.natReg 1 then undirected w x y else
    undirected w x y - undirected w (s.natReg 3) x - undirected w (s.natReg 3) y

def machineCell (s : Registers) (w : Nat → Nat → ℝ) : ℝ :=
  let x := s.natReg 10
  let y := s.natReg (s.natReg 4+s.natReg 8)
  let e := machineEffective s w
  if s.natReg 19 ≤ s.natReg 1 then
    let v := e x y - e (s.natReg 16) x - e (s.natReg 16) y
    (v + (if x=s.natReg 15 then s.realReg 6 else 0)) +
      (if y=s.natReg 15 then s.realReg 6 else 0)
  else e x y

def CellFinished (s t : Registers) (w : Nat → Nat → ℝ) : Prop :=
  t.pc = 48 ∧ t.natReg 8 = s.natReg 8 + s.natReg 2 ∧
  t.query = Function.update s.query (s.natReg 7,s.natReg 8) (machineCell s w) ∧
  (∀ r, r≠8 → r≠9 → r≠11 → t.natReg r=s.natReg r) ∧
  (∀ r, r<8 → t.realReg r=s.realReg r)

def DidCell (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) : Prop :=
  ∃ k ≤ 32, ∃ t, W254.Exec (program tour) w o limit k s t ∧ CellFinished s t w


private structure CellSnap where
  pc : Nat
  n8 : Nat
  n9 : Nat
  n11 : Nat
  r8 : ℝ
  r9 : ℝ
  r10 : ℝ
  r11 : ℝ
  query : Nat × Nat → ℝ

@[local simp] private def cellN (s : Registers) (v : CellSnap) (i : Nat) : Nat :=
  if i = 8 then v.n8 else if i = 9 then v.n9 else if i = 11 then v.n11 else s.natReg i
@[local simp] private def cellR (s : Registers) (v : CellSnap) (i : Nat) : ℝ :=
  if i = 8 then v.r8 else if i = 9 then v.r9 else if i = 10 then v.r10 else if i = 11 then v.r11 else s.realReg i
@[local simp] private def cellExpand (s : Registers) (v : CellSnap) : Registers :=
  ⟨v.pc,cellN s v,cellR s v,v.query⟩

@[local simp] private def cellInitial (s : Registers) : CellSnap :=
  ⟨s.pc,s.natReg 8,s.natReg 9,s.natReg 11,s.realReg 8,s.realReg 9,s.realReg 10,s.realReg 11,s.query⟩

private theorem cellInitial_correct (s : Registers) : cellExpand s (cellInitial s) = s := by
  cases s with
  | mk pc nr rr q =>
    have hn : cellN ⟨pc,nr,rr,q⟩ (cellInitial ⟨pc,nr,rr,q⟩)=nr := by
      funext i
      simp only [cellN,cellInitial]
      split <;> rename_i h8
      · rw [h8]
      split <;> rename_i h9
      · rw [h9]
      split <;> rename_i h11
      · rw [h11]
      rfl
    have hr : cellR ⟨pc,nr,rr,q⟩ (cellInitial ⟨pc,nr,rr,q⟩)=rr := by
      funext i
      simp only [cellR,cellInitial]
      split <;> rename_i h8
      · rw [h8]
      split <;> rename_i h9
      · rw [h9]
      split <;> rename_i h10
      · rw [h10]
      split <;> rename_i h11
      · rw [h11]
      rfl
    change Registers.mk pc _ _ q = Registers.mk pc nr rr q
    rw [hn,hr]

private theorem cell_registers_eq {a b : Registers} (pc : a.pc=b.pc)
    (nr : ∀ i, a.natReg i=b.natReg i) (rr : ∀ i, a.realReg i=b.realReg i)
    (q : a.query=b.query) : a=b := by
  cases a with | mk ac an ar aq =>
    cases b with | mk bc bn br bq =>
      change ac = bc at pc
      change aq = bq at q
      rw [pc, show an=bn from funext nr, show ar=br from funext rr, q]

private theorem cell_single {i : Nat} (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (lim : Nat)
    (s t : Registers) (hi : i<217) (pc : s.pc=i) (eq : advance (codeAt tour i) s w o lim=t) :
    W254.Exec (program tour) w o lim 1 s t := by
  have hlen : i < (program tour).length := by rw [program_length]; exact hi
  have hit : (program tour)[s.pc]?=some (codeAt tour i) := by
    rw [pc]
    simp only [codeAt,List.getElem?_eq_getElem hlen,Option.getD_some]
  rw [← eq]
  exact W254.Steps.single hit

attribute [local simp] aligned follow advance Function.update

@[local simp] private def ca49 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 50, n9 := s.natReg 4 + v.n8}
private theorem cell_tick_49 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=49) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca49 s w v)) := by
  apply cell_single (i:=49) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca50 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 51, n11 := cellN s v (v.n9)}
private theorem cell_tick_50 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=50) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca50 s w v)) := by
  apply cell_single (i:=50) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca51 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 52, r8 := undirected w (s.natReg 10) (v.n11)}
private theorem cell_tick_51 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=51) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca51 s w v)) := by
  apply cell_single (i:=51) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca52 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 20 ≤ s.natReg 1 then 57 else 53}
private theorem cell_tick_52 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=52) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca52 s w v)) := by
  apply cell_single (i:=52) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca53 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 54, r11 := undirected w (s.natReg 3) (s.natReg 10)}
private theorem cell_tick_53 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=53) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca53 s w v)) := by
  apply cell_single (i:=53) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca54 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 55, r8 := v.r8 - v.r11}
private theorem cell_tick_54 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=54) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca54 s w v)) := by
  apply cell_single (i:=54) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca55 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 56, r11 := undirected w (s.natReg 3) (v.n11)}
private theorem cell_tick_55 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=55) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca55 s w v)) := by
  apply cell_single (i:=55) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca56 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 57, r8 := v.r8 - v.r11}
private theorem cell_tick_56 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=56) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca56 s w v)) := by
  apply cell_single (i:=56) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca57 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 19 ≤ s.natReg 1 then 58 else 78}
private theorem cell_tick_57 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=57) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca57 s w v)) := by
  apply cell_single (i:=57) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca58 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 59, r9 := undirected w (s.natReg 16) (s.natReg 10)}
private theorem cell_tick_58 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=58) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca58 s w v)) := by
  apply cell_single (i:=58) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca59 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 20 ≤ s.natReg 1 then 64 else 60}
private theorem cell_tick_59 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=59) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca59 s w v)) := by
  apply cell_single (i:=59) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca60 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 61, r11 := undirected w (s.natReg 3) (s.natReg 16)}
private theorem cell_tick_60 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=60) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca60 s w v)) := by
  apply cell_single (i:=60) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca61 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 62, r9 := v.r9 - v.r11}
private theorem cell_tick_61 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=61) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca61 s w v)) := by
  apply cell_single (i:=61) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca62 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 63, r11 := undirected w (s.natReg 3) (s.natReg 10)}
private theorem cell_tick_62 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=62) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca62 s w v)) := by
  apply cell_single (i:=62) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca63 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 64, r9 := v.r9 - v.r11}
private theorem cell_tick_63 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=63) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca63 s w v)) := by
  apply cell_single (i:=63) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca64 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 65, r10 := undirected w (s.natReg 16) (v.n11)}
private theorem cell_tick_64 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=64) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca64 s w v)) := by
  apply cell_single (i:=64) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca65 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 20 ≤ s.natReg 1 then 70 else 66}
private theorem cell_tick_65 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=65) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca65 s w v)) := by
  apply cell_single (i:=65) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca66 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 67, r11 := undirected w (s.natReg 3) (s.natReg 16)}
private theorem cell_tick_66 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=66) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca66 s w v)) := by
  apply cell_single (i:=66) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca67 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 68, r10 := v.r10 - v.r11}
private theorem cell_tick_67 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=67) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca67 s w v)) := by
  apply cell_single (i:=67) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca68 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 69, r11 := undirected w (s.natReg 3) (v.n11)}
private theorem cell_tick_68 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=68) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca68 s w v)) := by
  apply cell_single (i:=68) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca69 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 70, r10 := v.r10 - v.r11}
private theorem cell_tick_69 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=69) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca69 s w v)) := by
  apply cell_single (i:=69) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca70 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 71, r8 := v.r8 - v.r9}
private theorem cell_tick_70 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=70) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca70 s w v)) := by
  apply cell_single (i:=70) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca71 (_s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 72, r8 := v.r8 - v.r10}
private theorem cell_tick_71 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=71) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca71 s w v)) := by
  apply cell_single (i:=71) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca72 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 10 ≤ s.natReg 15 then 73 else 75}
private theorem cell_tick_72 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=72) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca72 s w v)) := by
  apply cell_single (i:=72) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca73 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 15 ≤ s.natReg 10 then 74 else 75}
private theorem cell_tick_73 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=73) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca73 s w v)) := by
  apply cell_single (i:=73) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca74 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 75, r8 := v.r8 + s.realReg 6}
private theorem cell_tick_74 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=74) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca74 s w v)) := by
  apply cell_single (i:=74) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca75 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if v.n11 ≤ s.natReg 15 then 76 else 78}
private theorem cell_tick_75 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=75) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca75 s w v)) := by
  apply cell_single (i:=75) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca76 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 15 ≤ v.n11 then 77 else 78}
private theorem cell_tick_76 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=76) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca76 s w v)) := by
  apply cell_single (i:=76) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca77 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 78, r8 := v.r8 + s.realReg 6}
private theorem cell_tick_77 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=77) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca77 s w v)) := by
  apply cell_single (i:=77) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca78 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 79, query := Function.update v.query (s.natReg 7,v.n8) (v.r8)}
private theorem cell_tick_78 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=78) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca78 s w v)) := by
  apply cell_single (i:=78) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca79 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := 80, n8 := v.n8 + s.natReg 2}
private theorem cell_tick_79 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=79) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca79 s w v)) := by
  apply cell_single (i:=79) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def ca80 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap := {v with pc := if s.natReg 1 ≤ s.natReg 1 then 48 else 48}
private theorem cell_tick_80 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=80) :
    W254.Exec (program tour) w o lim 1 (cellExpand s v) (cellExpand s (ca80 s w v)) := by
  apply cell_single (i:=80) tour w o lim _ _ (by decide) pc
  apply cell_registers_eq
  · simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h11 : j=11 <;> simp_all
  · intro j
    by_cases h8 : j=8 <;> by_cases h9 : j=9 <;> by_cases h10 : j=10 <;> by_cases h11 : j=11 <;> simp_all
  · simp_all

@[local simp] private def cb49 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  let a := s.natReg 4 + v.n8
  let y := cellN s {v with n9:=a} a
  {v with pc:=52,n9:=a,n11:=y,r8:=undirected w (s.natReg 10) y}

set_option maxHeartbeats 550000 in
private theorem cell_block_49 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=49) :
    ∃ k ≤ 3, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb49 s w v)) := by
  have t49 := cell_tick_49 s tour w o lim v pc
  let v49 := ca49 s w v
  have t50 := cell_tick_50 s tour w o lim v49 (by simp +zetaDelta [*])
  let v50 := ca50 s w v49
  have t51 := cell_tick_51 s tour w o lim v50 (by simp +zetaDelta [*])
  let v51 := ca51 s w v50
  refine ⟨1+1+1,by decide,?_⟩
  have run := t49 |>.trans t50 |>.trans t51
  change W254.Exec _ _ _ _ _ _ (cellExpand s v51) at run
  have eq : v51=cb49 s w v := by
    simp +zetaDelta [*]
  rw [eq] at run
  exact run

@[local simp] private def cb52 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  {v with pc:=57, r8:=if s.natReg 20 ≤ s.natReg 1 then v.r8 else
      v.r8-undirected w (s.natReg 3) (s.natReg 10)-undirected w (s.natReg 3) v.n11, r11:=if s.natReg 20 ≤ s.natReg 1 then v.r11 else undirected w (s.natReg 3) v.n11}

set_option maxHeartbeats 550000 in
private theorem cell_block_52 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=52) :
    ∃ k ≤ 5, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb52 s w v)) := by
  by_cases choice : s.natReg 20 ≤ s.natReg 1
  · have t52 := cell_tick_52 s tour w o lim v pc
    let v52 := ca52 s w v
    refine ⟨1,by decide,?_⟩
    have run := t52
    change W254.Exec _ _ _ _ _ _ (cellExpand s v52) at run
    have eq : v52=cb52 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have t52 := cell_tick_52 s tour w o lim v pc
    let v52 := ca52 s w v
    have t53 := cell_tick_53 s tour w o lim v52 (by simp +zetaDelta [*])
    let v53 := ca53 s w v52
    have t54 := cell_tick_54 s tour w o lim v53 (by simp +zetaDelta [*])
    let v54 := ca54 s w v53
    have t55 := cell_tick_55 s tour w o lim v54 (by simp +zetaDelta [*])
    let v55 := ca55 s w v54
    have t56 := cell_tick_56 s tour w o lim v55 (by simp +zetaDelta [*])
    let v56 := ca56 s w v55
    refine ⟨1+1+1+1+1,by decide,?_⟩
    have run := t52 |>.trans t53 |>.trans t54 |>.trans t55 |>.trans t56
    change W254.Exec _ _ _ _ _ _ (cellExpand s v56) at run
    have eq : v56=cb52 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run

@[local simp] private def cb59 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  {v with pc:=64, r9:=if s.natReg 20 ≤ s.natReg 1 then v.r9 else
      v.r9-undirected w (s.natReg 3) (s.natReg 16)-undirected w (s.natReg 3) (s.natReg 10), r11:=if s.natReg 20 ≤ s.natReg 1 then v.r11 else undirected w (s.natReg 3) (s.natReg 10)}

set_option maxHeartbeats 550000 in
private theorem cell_block_59 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=59) :
    ∃ k ≤ 5, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb59 s w v)) := by
  by_cases choice : s.natReg 20 ≤ s.natReg 1
  · have t59 := cell_tick_59 s tour w o lim v pc
    let v59 := ca59 s w v
    refine ⟨1,by decide,?_⟩
    have run := t59
    change W254.Exec _ _ _ _ _ _ (cellExpand s v59) at run
    have eq : v59=cb59 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have t59 := cell_tick_59 s tour w o lim v pc
    let v59 := ca59 s w v
    have t60 := cell_tick_60 s tour w o lim v59 (by simp +zetaDelta [*])
    let v60 := ca60 s w v59
    have t61 := cell_tick_61 s tour w o lim v60 (by simp +zetaDelta [*])
    let v61 := ca61 s w v60
    have t62 := cell_tick_62 s tour w o lim v61 (by simp +zetaDelta [*])
    let v62 := ca62 s w v61
    have t63 := cell_tick_63 s tour w o lim v62 (by simp +zetaDelta [*])
    let v63 := ca63 s w v62
    refine ⟨1+1+1+1+1,by decide,?_⟩
    have run := t59 |>.trans t60 |>.trans t61 |>.trans t62 |>.trans t63
    change W254.Exec _ _ _ _ _ _ (cellExpand s v63) at run
    have eq : v63=cb59 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run

@[local simp] private def cb65 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  {v with pc:=70, r10:=if s.natReg 20 ≤ s.natReg 1 then v.r10 else
      v.r10-undirected w (s.natReg 3) (s.natReg 16)-undirected w (s.natReg 3) v.n11, r11:=if s.natReg 20 ≤ s.natReg 1 then v.r11 else undirected w (s.natReg 3) v.n11}

set_option maxHeartbeats 550000 in
private theorem cell_block_65 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=65) :
    ∃ k ≤ 5, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb65 s w v)) := by
  by_cases choice : s.natReg 20 ≤ s.natReg 1
  · have t65 := cell_tick_65 s tour w o lim v pc
    let v65 := ca65 s w v
    refine ⟨1,by decide,?_⟩
    have run := t65
    change W254.Exec _ _ _ _ _ _ (cellExpand s v65) at run
    have eq : v65=cb65 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have t65 := cell_tick_65 s tour w o lim v pc
    let v65 := ca65 s w v
    have t66 := cell_tick_66 s tour w o lim v65 (by simp +zetaDelta [*])
    let v66 := ca66 s w v65
    have t67 := cell_tick_67 s tour w o lim v66 (by simp +zetaDelta [*])
    let v67 := ca67 s w v66
    have t68 := cell_tick_68 s tour w o lim v67 (by simp +zetaDelta [*])
    let v68 := ca68 s w v67
    have t69 := cell_tick_69 s tour w o lim v68 (by simp +zetaDelta [*])
    let v69 := ca69 s w v68
    refine ⟨1+1+1+1+1,by decide,?_⟩
    have run := t65 |>.trans t66 |>.trans t67 |>.trans t68 |>.trans t69
    change W254.Exec _ _ _ _ _ _ (cellExpand s v69) at run
    have eq : v69=cb65 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run

@[local simp] private def cb72 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  {v with pc:=75,r8:=v.r8+(if s.natReg 10=s.natReg 15 then s.realReg 6 else 0)}

set_option maxHeartbeats 550000 in
private theorem cell_block_72 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=72) :
    ∃ k ≤ 3, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb72 s w v)) := by
  rcases Nat.lt_trichotomy (s.natReg 10) (s.natReg 15) with choice | choice | choice
  · have f0 : s.natReg 10 ≤ s.natReg 15 := by omega
    have f1 : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
    have f2 : s.natReg 10 ≠ s.natReg 15 := by omega
    have t72 := cell_tick_72 s tour w o lim v pc
    let v72 := ca72 s w v
    have t73 := cell_tick_73 s tour w o lim v72 (by simp +zetaDelta [*])
    let v73 := ca73 s w v72
    refine ⟨1+1,by decide,?_⟩
    have run := t72 |>.trans t73
    change W254.Exec _ _ _ _ _ _ (cellExpand s v73) at run
    have eq : v73=cb72 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have f0 : s.natReg 10 ≤ s.natReg 15 := by omega
    have f1 : s.natReg 15 ≤ s.natReg 10 := by omega
    have f2 : s.natReg 10=s.natReg 15 := by omega
    have t72 := cell_tick_72 s tour w o lim v pc
    let v72 := ca72 s w v
    have t73 := cell_tick_73 s tour w o lim v72 (by simp +zetaDelta [*])
    let v73 := ca73 s w v72
    have t74 := cell_tick_74 s tour w o lim v73 (by simp +zetaDelta [*])
    let v74 := ca74 s w v73
    refine ⟨1+1+1,by decide,?_⟩
    have run := t72 |>.trans t73 |>.trans t74
    change W254.Exec _ _ _ _ _ _ (cellExpand s v74) at run
    have eq : v74=cb72 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have f0 : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
    have f1 : s.natReg 15 ≤ s.natReg 10 := by omega
    have f2 : s.natReg 10 ≠ s.natReg 15 := by omega
    have t72 := cell_tick_72 s tour w o lim v pc
    let v72 := ca72 s w v
    refine ⟨1,by decide,?_⟩
    have run := t72
    change W254.Exec _ _ _ _ _ _ (cellExpand s v72) at run
    have eq : v72=cb72 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run

@[local simp] private def cb75 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  {v with pc:=78,r8:=v.r8+(if v.n11=s.natReg 15 then s.realReg 6 else 0)}

set_option maxHeartbeats 550000 in
private theorem cell_block_75 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=75) :
    ∃ k ≤ 3, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb75 s w v)) := by
  rcases Nat.lt_trichotomy (v.n11) (s.natReg 15) with choice | choice | choice
  · have f0 : v.n11 ≤ s.natReg 15 := by omega
    have f1 : ¬ s.natReg 15 ≤ v.n11 := by omega
    have f2 : v.n11 ≠ s.natReg 15 := by omega
    have t75 := cell_tick_75 s tour w o lim v pc
    let v75 := ca75 s w v
    have t76 := cell_tick_76 s tour w o lim v75 (by simp +zetaDelta [*])
    let v76 := ca76 s w v75
    refine ⟨1+1,by decide,?_⟩
    have run := t75 |>.trans t76
    change W254.Exec _ _ _ _ _ _ (cellExpand s v76) at run
    have eq : v76=cb75 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have f0 : v.n11 ≤ s.natReg 15 := by omega
    have f1 : s.natReg 15 ≤ v.n11 := by omega
    have f2 : v.n11=s.natReg 15 := by omega
    have t75 := cell_tick_75 s tour w o lim v pc
    let v75 := ca75 s w v
    have t76 := cell_tick_76 s tour w o lim v75 (by simp +zetaDelta [*])
    let v76 := ca76 s w v75
    have t77 := cell_tick_77 s tour w o lim v76 (by simp +zetaDelta [*])
    let v77 := ca77 s w v76
    refine ⟨1+1+1,by decide,?_⟩
    have run := t75 |>.trans t76 |>.trans t77
    change W254.Exec _ _ _ _ _ _ (cellExpand s v77) at run
    have eq : v77=cb75 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run
  · have f0 : ¬ v.n11 ≤ s.natReg 15 := by omega
    have f1 : s.natReg 15 ≤ v.n11 := by omega
    have f2 : v.n11 ≠ s.natReg 15 := by omega
    have t75 := cell_tick_75 s tour w o lim v pc
    let v75 := ca75 s w v
    refine ⟨1,by decide,?_⟩
    have run := t75
    change W254.Exec _ _ _ _ _ _ (cellExpand s v75) at run
    have eq : v75=cb75 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run

@[local simp] private def cb78 (s : Registers) (_w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  {v with pc:=48,n8:=v.n8+s.natReg 2,query:=Function.update v.query (s.natReg 7,v.n8) v.r8}

set_option maxHeartbeats 550000 in
private theorem cell_block_78 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=78) :
    ∃ k ≤ 3, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb78 s w v)) := by
  have t78 := cell_tick_78 s tour w o lim v pc
  let v78 := ca78 s w v
  have t79 := cell_tick_79 s tour w o lim v78 (by simp +zetaDelta [*])
  let v79 := ca79 s w v78
  have t80 := cell_tick_80 s tour w o lim v79 (by simp +zetaDelta [*])
  let v80 := ca80 s w v79
  refine ⟨1+1+1,by decide,?_⟩
  have run := t78 |>.trans t79 |>.trans t80
  change W254.Exec _ _ _ _ _ _ (cellExpand s v80) at run
  have eq : v80=cb78 s w v := by
    simp +zetaDelta [*]
  rw [eq] at run
  exact run

@[local simp] private def cb57 (s : Registers) (w : Nat → Nat → ℝ) (v : CellSnap) : CellSnap :=
  if s.natReg 19 ≤ s.natReg 1 then
    let a := machineEffective s w (s.natReg 16) (s.natReg 10)
    let b := machineEffective s w (s.natReg 16) v.n11
    {v with pc:=78, r9:=a, r10:=b, r8:=((v.r8-a-b)+(if s.natReg 10=s.natReg 15 then s.realReg 6 else 0))+
         (if v.n11=s.natReg 15 then s.realReg 6 else 0), r11:=if s.natReg 20 ≤ s.natReg 1 then v.r11 else undirected w (s.natReg 3) v.n11}
  else {v with pc:=78}

set_option maxHeartbeats 550000 in
private theorem cell_block_57 (s : Registers) (tour : Bool) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (lim : Nat) (v : CellSnap) (pc : v.pc=57) :
    ∃ k ≤ 21, W254.Exec (program tour) w o lim k (cellExpand s v) (cellExpand s (cb57 s w v)) := by
  by_cases choice : s.natReg 19 ≤ s.natReg 1
  · have t57 := cell_tick_57 s tour w o lim v pc
    let v57 := ca57 s w v
    have t58 := cell_tick_58 s tour w o lim v57 (by simp +zetaDelta [*])
    let v58 := ca58 s w v57
    obtain ⟨k59,cost59,t59⟩ := cell_block_59 s tour w o lim v58 (by simp +zetaDelta [*])
    let v59 := cb59 s w v58
    have t64 := cell_tick_64 s tour w o lim v59 (by simp +zetaDelta [*])
    let v64 := ca64 s w v59
    obtain ⟨k65,cost65,t65⟩ := cell_block_65 s tour w o lim v64 (by simp +zetaDelta [*])
    let v65 := cb65 s w v64
    have t70 := cell_tick_70 s tour w o lim v65 (by simp +zetaDelta [*])
    let v70 := ca70 s w v65
    have t71 := cell_tick_71 s tour w o lim v70 (by simp +zetaDelta [*])
    let v71 := ca71 s w v70
    obtain ⟨k72,cost72,t72⟩ := cell_block_72 s tour w o lim v71 (by simp +zetaDelta [*])
    let v72 := cb72 s w v71
    obtain ⟨k75,cost75,t75⟩ := cell_block_75 s tour w o lim v72 (by simp +zetaDelta [*])
    let v75 := cb75 s w v72
    refine ⟨1+1+k59+1+k65+1+1+k72+k75,by omega,?_⟩
    have run := t57 |>.trans t58 |>.trans t59 |>.trans t64 |>.trans t65 |>.trans t70 |>.trans t71 |>.trans t72 |>.trans t75
    change W254.Exec _ _ _ _ _ _ (cellExpand s v75) at run
    have eq : v75=cb57 s w v := by
      by_cases mode : s.natReg 20 ≤ s.natReg 1 <;> simp +zetaDelta [machineEffective, *]
    rw [eq] at run
    exact run
  · have t57 := cell_tick_57 s tour w o lim v pc
    let v57 := ca57 s w v
    refine ⟨1,by decide,?_⟩
    have run := t57
    change W254.Exec _ _ _ _ _ _ (cellExpand s v57) at run
    have eq : v57=cb57 s w v := by
      simp +zetaDelta [*]
    rw [eq] at run
    exact run

set_option maxHeartbeats 700000 in
theorem matrix_cell (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=49) (base : 32 ≤ s.natReg 4) : DidCell tour w o limit s := by
  let a := cellInitial s
  obtain ⟨ka,ha,ea⟩ := cell_block_49 s tour w o limit a pc
  let b := cb49 s w a
  obtain ⟨kb,hb,eb⟩ := cell_block_52 s tour w o limit b rfl
  let c := cb52 s w b
  obtain ⟨kc,hc,ec⟩ := cell_block_57 s tour w o limit c rfl
  let d := cb57 s w c
  have dpc : d.pc=78 := by
    by_cases flag : s.natReg 19 ≤ s.natReg 1 <;> simp +zetaDelta [*]
  obtain ⟨kd,hd,ed⟩ := cell_block_78 s tour w o limit d dpc
  let t := cb78 s w d
  have run := ea.trans eb |>.trans ec |>.trans ed
  change W254.Exec _ _ _ _ _ (cellExpand s (cellInitial s)) (cellExpand s t) at run
  rw [cellInitial_correct] at run
  have a8 : s.natReg 4+s.natReg 8 ≠ 8 := by omega
  have a9 : s.natReg 4+s.natReg 8 ≠ 9 := by omega
  have a11 : s.natReg 4+s.natReg 8 ≠ 11 := by omega
  refine ⟨ka+kb+kc+kd,by omega,cellExpand s t,run,rfl,?_,?_,?_,?_⟩
  · by_cases flag : s.natReg 19 ≤ s.natReg 1 <;> simp +zetaDelta [*]
  · by_cases flag : s.natReg 19 ≤ s.natReg 1 <;>
      by_cases mode : s.natReg 20 ≤ s.natReg 1 <;> simp +zetaDelta [machineCell,machineEffective, *]
  · intro i i8 i9 i11
    simp [*]
  · intro i small
    have i8 : i≠8 := by omega
    have i9 : i≠9 := by omega
    have i10 : i≠10 := by omega
    have i11 : i≠11 := by omega
    simp [*]

end OMA.TspRecovery
